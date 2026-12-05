module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne,
   "On the Pythagoras number for polynomials of degree 4 in 5 variables",
   arXiv:2306.05959 (v1), https://arxiv.org/abs/2306.05959v1. Original paper copyright (c) 2023
   Santiago Laplagne, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2306_05959.GramDualCone

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The Four-Variable Boundary Form and Its Supporting Dual Matrix

This module formalizes Example 2.1 and the $10 \times 10$ positive
semidefinite dual matrix $A$ of `arXiv:2306.05959v1`:

1. **Ordered monomial basis of $H_{4,2}$**: `basis42` indexing the 10 degree-2 monomials in 4
   variables in the order $(x_1^2, x_1 x_2, x_1 x_3, x_1 x_4, x_2^2, x_2 x_3, x_2 x_4, x_3^2,
   x_3 x_4, x_4^2)$.
2. **Four-variable SOS form $g_4$**: `laplagneP4` ($p_1, \dots, p_4$) and `laplagneG4`
   ($g_4 = \sum_{i=1}^4 p_i^2$), together with linear independence of `laplagneP4` and strict
   positivity of $g_4$ on $\mathbb{R}^4 \setminus \{0\}$ (`laplagneG4_eval_pos`).
3. **Supporting dual functional and PSD matrix $A$**: `laplagneMatrixA` ($10 \times 10$), its
   symmetry and positive semidefiniteness (`laplagneMatrixA_posSemidef`), exact kernel
   $\ker A = \langle p_1, p_2, p_3, p_4 \rangle_{\mathbb{R}}$
   (`laplagneMatrixA_mulVec_eq_zero_iff`), and the supporting dual form `laplagneDualForm4`
   proving $g_4 \in \partial \Sigma_{4,4}$ (`laplagneG4Hom_mem_frontier_homogeneousSOSCone`).
4. **Uniqueness up to orthogonal transformations (Example 2.1)**: span containment
   (`mem_span_laplagneP4_of_sum_sq_eq`), linear independence of the 10 symmetric products
   $p_j p_k$ (`eq_zero_of_sum_mul_laplagneP4_eq_zero`), Gram-matrix rigidity
   (`transpose_mul_self_eq_one_of_sum_sq_laplagneG4`), orthogonal uniqueness
   (`orthogonalGroup_of_four_sum_sq_eq`), impossibility of 3 squares
   (`not_hasSOSLengthAtMost_three_laplagneG4`), and uniqueness of the positive semidefinite Gram
   matrix (`existsUnique_mem_gramSpectrahedron_laplagneG4`).

## Main declarations

* `Papers.arxiv_2306_05959.basis42`.
* `Papers.arxiv_2306_05959.laplagneP4`, `Papers.arxiv_2306_05959.laplagneG4`,
  `Papers.arxiv_2306_05959.laplagneG4Hom`,
  `Papers.arxiv_2306_05959.linearIndependent_laplagneP4`,
  `Papers.arxiv_2306_05959.laplagneG4_eval_pos`.
* `Papers.arxiv_2306_05959.laplagneMatrixA`,
  `Papers.arxiv_2306_05959.laplagneMatrixA_posSemidef`,
  `Papers.arxiv_2306_05959.laplagneMatrixA_mulVec_eq_zero_iff`,
  `Papers.arxiv_2306_05959.laplagneDualForm4`,
  `Papers.arxiv_2306_05959.laplagneG4Hom_mem_frontier_homogeneousSOSCone`.
* `Papers.arxiv_2306_05959.mem_span_laplagneP4_of_sum_sq_eq`,
  `Papers.arxiv_2306_05959.eq_zero_of_sum_mul_laplagneP4_eq_zero`,
  `Papers.arxiv_2306_05959.transpose_mul_self_eq_one_of_sum_sq_laplagneG4`,
  `Papers.arxiv_2306_05959.orthogonalGroup_of_four_sum_sq_eq`,
  `Papers.arxiv_2306_05959.not_hasSOSLengthAtMost_three_laplagneG4`,
  `Papers.arxiv_2306_05959.existsUnique_mem_gramSpectrahedron_laplagneG4`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Section 2.1, Example 2.1 (`\label{ex:44sumOf4}`, lines 243–253):
  `laplagneP4`, `laplagneP4_def`, `isHomogeneous_laplagneP4`, `laplagneP4Hom`,
  `linearIndependent_laplagneP4`, `laplagneG4`, `laplagneG4_def`, `isHomogeneous_laplagneG4`,
  `laplagneG4Hom`, `laplagneG4_hasSOSLengthAtMost_four`, `laplagneG4Hom_mem_homogeneousSOSCone`,
  `laplagneG4_eval_pos`, `laplagneG4Hom_mem_frontier_homogeneousSOSCone`,
  `mem_span_laplagneP4_of_sum_sq_eq`, `eq_zero_of_sum_mul_laplagneP4_eq_zero`,
  `transpose_mul_self_eq_one_of_sum_sq_laplagneG4`, `orthogonalGroup_of_four_sum_sq_eq`,
  `not_hasSOSLengthAtMost_three_laplagneG4`, `existsUnique_mem_gramSpectrahedron_laplagneG4`.
* Section 2, Proposition 2.5 matrix block $A$ (lines 329–345):
  `monom42Exp`, `equivMonomial42`, `basis42`, `laplagneMatrixA`, `laplagneMatrixA_isSymm`,
  `laplagneMatrixA_posSemidef`, `laplagneMatrixA_mulVec_eq_zero_iff`, `laplagneDualWeight4`,
  `laplagneDualForm4`, `toMatrix_sosDualBilinForm_laplagneDualForm4`,
  `laplagneDualForm4_mem_dualSOSCone`, `laplagneDualForm4_ne_zero`,
  `laplagneDualForm4_apply_laplagneG4`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

private lemma sum_univ_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-! ### 1. Ordered monomial basis of $H_{4,2}$ -/

section Basis42

/-- The 10 degree-2 monomial exponents in 4 variables ordered as
$(x_1^2, x_1 x_2, x_1 x_3, x_1 x_4, x_2^2, x_2 x_3, x_2 x_4, x_3^2, x_3 x_4, x_4^2)$. -/
noncomputable def monom42Exp : Fin 10 → (Fin 4) →₀ ℕ
  | 0 => Finsupp.single 0 2
  | 1 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 3 => Finsupp.single 0 1 + Finsupp.single 3 1
  | 4 => Finsupp.single 1 2
  | 5 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 6 => Finsupp.single 1 1 + Finsupp.single 3 1
  | 7 => Finsupp.single 2 2
  | 8 => Finsupp.single 2 1 + Finsupp.single 3 1
  | 9 => Finsupp.single 3 2

/-- Every exponent in `monom42Exp` has total degree 2. -/
theorem monom42Exp_degree (i : Fin 10) : (monom42Exp i).degree = 2 := by
  fin_cases i <;> simp [monom42Exp, map_add]

/-- Inverse map from degree-2 monomial exponents in 4 variables to `Fin 10`. -/
noncomputable def invMonom42Exp (s : {s : (Fin 4) →₀ ℕ // s.degree = 2}) : Fin 10 :=
  if s.1 0 = 2 then 0
  else if s.1 0 = 1 ∧ s.1 1 = 1 then 1
  else if s.1 0 = 1 ∧ s.1 2 = 1 then 2
  else if s.1 0 = 1 ∧ s.1 3 = 1 then 3
  else if s.1 1 = 2 then 4
  else if s.1 1 = 1 ∧ s.1 2 = 1 then 5
  else if s.1 1 = 1 ∧ s.1 3 = 1 then 6
  else if s.1 2 = 2 then 7
  else if s.1 2 = 1 ∧ s.1 3 = 1 then 8
  else 9

/-- Left-inverse property of `invMonom42Exp`. -/
theorem invMonom42Exp_monom42Exp (i : Fin 10) :
    invMonom42Exp ⟨monom42Exp i, monom42Exp_degree i⟩ = i := by
  fin_cases i <;> simp [invMonom42Exp, monom42Exp]

/-- Right-inverse property of `invMonom42Exp`. -/
theorem monom42Exp_invMonom42Exp (s : {s : (Fin 4) →₀ ℕ // s.degree = 2}) :
    (⟨monom42Exp (invMonom42Exp s), monom42Exp_degree (invMonom42Exp s)⟩ :
      {s : (Fin 4) →₀ ℕ // s.degree = 2}) = s := by
  rcases s with ⟨s, hs⟩
  have hsum : s 0 + s 1 + s 2 + s 3 = 2 := by
    have hd : s.sum (fun _ e ↦ e) = 2 := hs
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
    simpa [Fin.sum_univ_four, add_assoc] using hd
  have h0 : s 0 ≤ 2 := by omega
  have h1 : s 1 ≤ 2 := by omega
  have h2 : s 2 ≤ 2 := by omega
  have h3 : s 3 ≤ 2 := by omega
  ext k
  interval_cases h0v : s 0 <;> interval_cases h1v : s 1 <;>
    interval_cases h2v : s 2 <;> interval_cases h3v : s 3 <;>
    try omega
  all_goals
    fin_cases k <;> simp [invMonom42Exp, monom42Exp, h0v, h1v, h2v, h3v]

/-- Bijection between `Fin 10` and the degree-2 monomial exponents in 4 variables. -/
noncomputable def equivMonomial42 : Fin 10 ≃ {s : (Fin 4) →₀ ℕ // s.degree = 2} where
  toFun i := ⟨monom42Exp i, monom42Exp_degree i⟩
  invFun := invMonom42Exp
  left_inv := invMonom42Exp_monom42Exp
  right_inv := monom42Exp_invMonom42Exp

/-- The ordered monomial basis of `homogeneousSubmodule (Fin 4) ℝ 2`. -/
noncomputable def basis42 : Module.Basis (Fin 10) ℝ (homogeneousSubmodule (Fin 4) ℝ 2) :=
  (TauCeti.homogeneousMonomialBasis (σ := Fin 4) (R := ℝ) 2).reindex equivMonomial42.symm

@[simp]
theorem coe_basis42_apply (i : Fin 10) :
    (basis42 i : MvPolynomial (Fin 4) ℝ) = monomial (monom42Exp i) 1 := by
  simp [basis42, equivMonomial42, TauCeti.coe_homogeneousMonomialBasis]

private lemma monomial_single_two {σ : Type*} (a : σ) :
    (monomial (Finsupp.single a 2) (1 : ℝ) : MvPolynomial σ ℝ) = X a ^ 2 := by
  rw [X_pow_eq_monomial]

private lemma monomial_single_add_single {σ : Type*} (a b : σ) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℝ) : MvPolynomial σ ℝ) =
      X a * X b := by
  rw [← pow_one (X a), ← pow_one (X b), X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

/-- Explicit polynomial expressions for the 10 basis elements of `basis42`. -/
theorem basis42_poly_eq (i : Fin 10) :
    (basis42 i : MvPolynomial (Fin 4) ℝ) =
      match i with
      | 0 => X 0 ^ 2
      | 1 => X 0 * X 1
      | 2 => X 0 * X 2
      | 3 => X 0 * X 3
      | 4 => X 1 ^ 2
      | 5 => X 1 * X 2
      | 6 => X 1 * X 3
      | 7 => X 2 ^ 2
      | 8 => X 2 * X 3
      | 9 => X 3 ^ 2 := by
  fin_cases i <;>
    simp only [coe_basis42_apply, monom42Exp, monomial_single_two, monomial_single_add_single]

end Basis42

/-! ### 2. The four-variable SOS form $g_4 = p_1^2 + p_2^2 + p_3^2 + p_4^2$ -/

section FourVarExample

/-- The four quadratic forms $p_1, p_2, p_3, p_4 \in \mathbb{R}[x_1, x_2, x_3, x_4]$ from
Example 2.1. -/
noncomputable def laplagneP4 : Fin 4 → MvPolynomial (Fin 4) ℝ
  | 0 => X 0 ^ 2 - X 3 ^ 2
  | 1 => X 1 ^ 2 - X 3 ^ 2
  | 2 => X 2 ^ 2 - X 3 ^ 2
  | 3 => -X 0 ^ 2 - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3

/-- Definitional formula for `laplagneP4`. -/
theorem laplagneP4_def :
    laplagneP4 = fun
      | (0 : Fin 4) => X 0 ^ 2 - X 3 ^ 2
      | 1 => X 1 ^ 2 - X 3 ^ 2
      | 2 => X 2 ^ 2 - X 3 ^ 2
      | 3 => -X 0 ^ 2 - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3 :=
  rfl

/-- Each generator `laplagneP4 i` is homogeneous of degree 2. -/
theorem isHomogeneous_laplagneP4 (i : Fin 4) : (laplagneP4 i).IsHomogeneous 2 := by
  fin_cases i
  · exact (isHomogeneous_X_pow (0 : Fin 4) 2).sub (isHomogeneous_X_pow 3 2)
  · exact (isHomogeneous_X_pow (1 : Fin 4) 2).sub (isHomogeneous_X_pow 3 2)
  · exact (isHomogeneous_X_pow (2 : Fin 4) 2).sub (isHomogeneous_X_pow 3 2)
  · have h00 : (-X (0 : Fin 4) ^ 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 2 :=
      (isHomogeneous_X_pow (0 : Fin 4) 2).neg
    have h01 := (isHomogeneous_X ℝ (0 : Fin 4)).mul (isHomogeneous_X ℝ 1)
    have h02 := (isHomogeneous_X ℝ (0 : Fin 4)).mul (isHomogeneous_X ℝ 2)
    have h03 := (isHomogeneous_X ℝ (0 : Fin 4)).mul (isHomogeneous_X ℝ 3)
    have h12 := (isHomogeneous_X ℝ (1 : Fin 4)).mul (isHomogeneous_X ℝ 2)
    have h13 := (isHomogeneous_X ℝ (1 : Fin 4)).mul (isHomogeneous_X ℝ 3)
    have h23 := (isHomogeneous_X ℝ (2 : Fin 4)).mul (isHomogeneous_X ℝ 3)
    simpa only [laplagneP4] using
      ((((((h00.sub h01).sub h02).add h03).sub h12).add h13).add h23)

/-- `laplagneP4 i` bundled in `homogeneousSubmodule (Fin 4) ℝ 2`. -/
noncomputable def laplagneP4Hom (i : Fin 4) : homogeneousSubmodule (Fin 4) ℝ 2 :=
  ⟨laplagneP4 i, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_laplagneP4 i)⟩

/-- Coordinate expansions of `laplagneP4Hom` in `basis42`. -/
theorem laplagneP4Hom_eq_basis42 :
    (laplagneP4Hom 0 = basis42 0 - basis42 9) ∧
    (laplagneP4Hom 1 = basis42 4 - basis42 9) ∧
    (laplagneP4Hom 2 = basis42 7 - basis42 9) ∧
    (laplagneP4Hom 3 = -basis42 0 - basis42 1 - basis42 2 + basis42 3 -
      basis42 5 + basis42 6 + basis42 8) := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [laplagneP4Hom, laplagneP4, basis42_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP4Hom, laplagneP4, basis42_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP4Hom, laplagneP4, basis42_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP4Hom, laplagneP4, basis42_poly_eq,
      Submodule.coe_add, Submodule.coe_sub, NegMemClass.coe_neg]

/-- The four quadratic generators `laplagneP4` are linearly independent over `ℝ`. -/
theorem linearIndependent_laplagneP4 : LinearIndependent ℝ laplagneP4 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrArg (eval ![0, 1, 0, 0]) hc
  have h2 := congrArg (eval ![0, 0, 1, 0]) hc
  have h3 := congrArg (eval ![0, 1, 1, 0]) hc
  have h0 := congrArg (eval ![1, 0, 0, 0]) hc
  simp [Fin.sum_univ_four, laplagneP4] at h0 h1 h2 h3
  have hc3 : c 3 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- The quartic form $g_4 = p_1^2 + p_2^2 + p_3^2 + p_4^2 \in \mathbb{R}[x_1, x_2, x_3, x_4]$ from
Example 2.1. -/
noncomputable def laplagneG4 : MvPolynomial (Fin 4) ℝ :=
  ∑ i : Fin 4, laplagneP4 i ^ 2

/-- Definitional formula for `laplagneG4`. -/
theorem laplagneG4_def : laplagneG4 = ∑ i : Fin 4, laplagneP4 i ^ 2 := rfl

/-- `laplagneG4` is homogeneous of degree 4. -/
theorem isHomogeneous_laplagneG4 : laplagneG4.IsHomogeneous 4 := by
  rw [laplagneG4_def]
  refine IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  rw [sq]
  exact (isHomogeneous_laplagneP4 i).mul (isHomogeneous_laplagneP4 i)

/-- `laplagneG4` bundled in `homogeneousSubmodule (Fin 4) ℝ 4`. -/
noncomputable def laplagneG4Hom : homogeneousSubmodule (Fin 4) ℝ 4 :=
  ⟨laplagneG4, (mem_homogeneousSubmodule 4 _).mpr isHomogeneous_laplagneG4⟩

/-- `laplagneG4` is a sum of 4 squares. -/
theorem laplagneG4_hasSOSLengthAtMost_four : HasSOSLengthAtMost 4 laplagneG4 :=
  ⟨laplagneP4, rfl⟩

/-- `laplagneG4Hom` belongs to `homogeneousSOSCone (Fin 4) 2`. -/
theorem laplagneG4Hom_mem_homogeneousSOSCone :
    laplagneG4Hom ∈ homogeneousSOSCone (Fin 4) 2 :=
  laplagneG4_hasSOSLengthAtMost_four.isSumSq

/-- Strict positivity of $g_4$: for every nonzero $x \in \mathbb{R}^4$, $g_4(x) > 0$. -/
theorem laplagneG4_eval_pos {x : Fin 4 → ℝ} (hx : x ≠ 0) : 0 < eval x laplagneG4 := by
  have hev : eval x laplagneG4 =
      eval x (laplagneP4 0) ^ 2 + eval x (laplagneP4 1) ^ 2 +
        eval x (laplagneP4 2) ^ 2 + eval x (laplagneP4 3) ^ 2 := by
    simp [laplagneG4, Fin.sum_univ_four, add_assoc]
  have hnonneg : 0 ≤ eval x laplagneG4 := by
    rw [hev]; positivity
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hx ?_
  rw [hev] at h0
  have hsq0 := sq_nonneg (eval x (laplagneP4 0))
  have hsq1 := sq_nonneg (eval x (laplagneP4 1))
  have hsq2 := sq_nonneg (eval x (laplagneP4 2))
  have hsq3 := sq_nonneg (eval x (laplagneP4 3))
  have hp0 : eval x (laplagneP4 0) = 0 := by nlinarith
  have hp1 : eval x (laplagneP4 1) = 0 := by nlinarith
  have hp2 : eval x (laplagneP4 2) = 0 := by nlinarith
  have hp3 : eval x (laplagneP4 3) = 0 := by nlinarith
  simp only [laplagneP4, map_sub, map_add, map_neg, map_pow, map_mul, eval_X] at hp0 hp1 hp2 hp3
  have hx0sq : x 0 ^ 2 = x 3 ^ 2 := sub_eq_zero.mp hp0
  have hx1sq : x 1 ^ 2 = x 3 ^ 2 := sub_eq_zero.mp hp1
  have hx2sq : x 2 ^ 2 = x 3 ^ 2 := sub_eq_zero.mp hp2
  rcases eq_or_ne (x 3) 0 with hx3 | hx3
  · simp [hx3] at hx0sq hx1sq hx2sq
    ext i; fin_cases i <;> simp [hx0sq, hx1sq, hx2sq, hx3]
  · exfalso
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0sq with h0 | h0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1sq with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2sq with h2 | h2
    all_goals
      rw [h0, h1, h2] at hp3
      have hsq_pos : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hx3
      nlinarith

end FourVarExample

/-! ### 3. The $10 \times 10$ supporting matrix $A$ and dual functional $\ell_4$ -/

section DualMatrix4

/-- Indicator for the four pure-square basis indices $\{0, 4, 7, 9\}$ in `basis42`. -/
def isPureSqIdx42 (i : Fin 10) : Bool :=
  i == 0 || i == 4 || i == 7 || i == 9

/-- Definitional formula for `isPureSqIdx42`. -/
theorem isPureSqIdx42_def (i : Fin 10) :
    isPureSqIdx42 i = (i == 0 || i == 4 || i == 7 || i == 9) := rfl

/-- Sign vector for the six mixed-monomial basis indices $\{1, 2, 3, 5, 6, 8\}$ in `basis42`. -/
def offDiagSign42 (i : Fin 10) : ℤ :=
  if i == 1 || i == 2 || i == 5 then -1
  else if i == 3 || i == 6 || i == 8 then 1
  else 0

/-- Definitional formula for `offDiagSign42`. -/
theorem offDiagSign42_def (i : Fin 10) :
    offDiagSign42 i =
      (if i == 1 || i == 2 || i == 5 then -1
       else if i == 3 || i == 6 || i == 8 then 1
       else 0) := rfl

private def laplagneMatrixAInt (i j : Fin 10) : ℤ :=
  if i == j || (isPureSqIdx42 i && isPureSqIdx42 j) then 6
  else if isPureSqIdx42 i then offDiagSign42 j
  else if isPureSqIdx42 j then offDiagSign42 i
  else if offDiagSign42 i == offDiagSign42 j then -1
  else 1

/-- The $10 \times 10$ symmetric positive semidefinite matrix $A$ supporting $g_4$ in
`basis42`. -/
def laplagneMatrixA : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    if i == j || (isPureSqIdx42 i && isPureSqIdx42 j) then 6
    else if isPureSqIdx42 i then (offDiagSign42 j : ℝ)
    else if isPureSqIdx42 j then (offDiagSign42 i : ℝ)
    else if offDiagSign42 i == offDiagSign42 j then -1
    else 1

/-- Definitional formula for `laplagneMatrixA`. -/
theorem laplagneMatrixA_def :
    laplagneMatrixA =
      Matrix.of fun i j ↦
        if i == j || (isPureSqIdx42 i && isPureSqIdx42 j) then 6
        else if isPureSqIdx42 i then (offDiagSign42 j : ℝ)
        else if isPureSqIdx42 j then (offDiagSign42 i : ℝ)
        else if offDiagSign42 i == offDiagSign42 j then -1
        else 1 := rfl

private lemma laplagneMatrixA_eq_intCast (i j : Fin 10) :
    laplagneMatrixA i j = (laplagneMatrixAInt i j : ℝ) := by
  simp only [laplagneMatrixA, laplagneMatrixAInt, Matrix.of_apply]
  split_ifs <;> norm_num

/-- `laplagneMatrixA` is symmetric. -/
theorem laplagneMatrixA_isSymm : laplagneMatrixA.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, laplagneMatrixA_eq_intCast, laplagneMatrixA_eq_intCast]
  have hsymm : ∀ a b : Fin 10, laplagneMatrixAInt a b = laplagneMatrixAInt b a := by decide
  exact congrArg Int.cast (hsymm j i)

/-- Exact sum-of-squares expansion of the quadratic form $v^T A v$:
$v^T A v = 6 (s + S/6)^2 + 7 \sum_{a=1}^6 (z_a - S/6)^2$, where $s = v_0 + v_4 + v_7 + v_9$,
$z = (-v_1, -v_2, v_3, -v_5, v_6, v_8)$, and $S = \sum_{a=1}^6 z_a$. -/
theorem dotProduct_laplagneMatrixA_mulVec_eq_sum_sq (v : Fin 10 → ℝ) :
    let s : ℝ := v 0 + v 4 + v 7 + v 9
    let z₁ : ℝ := -v 1
    let z₂ : ℝ := -v 2
    let z₃ : ℝ := v 3
    let z₄ : ℝ := -v 5
    let z₅ : ℝ := v 6
    let z₆ : ℝ := v 8
    let S : ℝ := z₁ + z₂ + z₃ + z₄ + z₅ + z₆
    v ⬝ᵥ laplagneMatrixA.mulVec v =
      6 * (s + S / 6) ^ 2 +
        7 * ((z₁ - S / 6) ^ 2 + (z₂ - S / 6) ^ 2 + (z₃ - S / 6) ^ 2 +
          (z₄ - S / 6) ^ 2 + (z₅ - S / 6) ^ 2 + (z₆ - S / 6) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_ten, laplagneMatrixA, Matrix.of_apply,
    isPureSqIdx42, offDiagSign42]
  norm_num
  ring

/-- `laplagneMatrixA` is positive semidefinite. -/
theorem laplagneMatrixA_posSemidef : laplagneMatrixA.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr laplagneMatrixA_isSymm, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_laplagneMatrixA_mulVec_eq_sum_sq]
  positivity

private def laplagneP4CoeffInt (i : Fin 4) (j : Fin 10) : ℤ :=
  match i, j with
  | 0, 0 => 1 | 0, 9 => -1
  | 1, 4 => 1 | 1, 9 => -1
  | 2, 7 => 1 | 2, 9 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1 | 3, 5 => -1 | 3, 6 => 1 | 3, 8 => 1
  | _, _ => 0

private lemma laplagneMatrixA_mulVec_laplagneP4Hom (i : Fin 4) :
    laplagneMatrixA.mulVec (basis42.equivFun (laplagneP4Hom i)) = 0 := by
  have hcoeff4 : basis42.equivFun (laplagneP4Hom i) = fun j ↦ (laplagneP4CoeffInt i j : ℝ) := by
    apply basis42.equivFun.symm.injective
    rw [basis42.equivFun.symm_apply_apply, Module.Basis.equivFun_symm_apply, sum_univ_ten]
    obtain ⟨hp0, hp1, hp2, hp3⟩ := laplagneP4Hom_eq_basis42
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [hp0, hp1, hp2, hp3, laplagneP4CoeffInt] <;> abel
  have hdec4 : ∀ (a : Fin 4) (r : Fin 10),
      ∑ j : Fin 10, laplagneMatrixAInt r j * laplagneP4CoeffInt a j = 0 := by decide
  ext r
  simp only [Matrix.mulVec, dotProduct, laplagneMatrixA_eq_intCast, hcoeff4, Pi.zero_apply]
  exact_mod_cast hdec4 i r

/-- The matrix kernel of `laplagneMatrixA` corresponds under `basis42` to the real span of
`laplagneP4Hom 0, ..., laplagneP4Hom 3`. -/
theorem laplagneMatrixA_mulVec_eq_zero_iff (v : Fin 10 → ℝ) :
    laplagneMatrixA.mulVec v = 0 ↔
      basis42.equivFun.symm v ∈ Submodule.span ℝ (Set.range laplagneP4Hom) := by
  refine ⟨fun hv ↦ ?_, fun hmem ↦ ?_⟩
  · have hq0 : v ⬝ᵥ laplagneMatrixA.mulVec v = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_laplagneMatrixA_mulVec_eq_sum_sq] at hq0
    set s : ℝ := v 0 + v 4 + v 7 + v 9
    set z₁ : ℝ := -v 1; set z₂ : ℝ := -v 2; set z₃ : ℝ := v 3
    set z₄ : ℝ := -v 5; set z₅ : ℝ := v 6; set z₆ : ℝ := v 8
    set S : ℝ := z₁ + z₂ + z₃ + z₄ + z₅ + z₆
    have hq_sum :
        (z₁ - S / 6) ^ 2 + (z₂ - S / 6) ^ 2 + (z₃ - S / 6) ^ 2 +
          (z₄ - S / 6) ^ 2 + (z₅ - S / 6) ^ 2 + (z₆ - S / 6) ^ 2 = 0 := by
      have h0 : 0 ≤ (s + S / 6) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (z₁ - S / 6) ^ 2 + (z₂ - S / 6) ^ 2 + (z₃ - S / 6) ^ 2 +
          (z₄ - S / 6) ^ 2 + (z₅ - S / 6) ^ 2 + (z₆ - S / 6) ^ 2 := by positivity
      linarith
    have h1 : 0 ≤ (z₁ - S / 6) ^ 2 := sq_nonneg _; have h2 : 0 ≤ (z₂ - S / 6) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (z₃ - S / 6) ^ 2 := sq_nonneg _; have h4 : 0 ≤ (z₄ - S / 6) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ (z₅ - S / 6) ^ 2 := sq_nonneg _; have h6 : 0 ≤ (z₆ - S / 6) ^ 2 := sq_nonneg _
    have hs : s + S / 6 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (s + S / 6)])
    have hz1 : z₁ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz2 : z₂ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz3 : z₃ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz4 : z₄ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz5 : z₅ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz6 : z₆ - S / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have heq : basis42.equivFun.symm v =
        (v 0 + v 3) • laplagneP4Hom 0 + v 4 • laplagneP4Hom 1 +
          v 7 • laplagneP4Hom 2 + v 3 • laplagneP4Hom 3 := by
      apply basis42.repr.injective; ext i
      rw [Module.Basis.equivFun_symm_apply]
      obtain ⟨hp0, hp1, hp2, hp3⟩ := laplagneP4Hom_eq_basis42
      rw [hp0, hp1, hp2, hp3]
      simp only [map_add, map_sub, map_neg, map_smul, Module.Basis.repr_self,
        Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, sum_univ_ten]
      dsimp [s, z₁, z₂, z₃, z₄, z₅, z₆, S] at hs hz1 hz2 hz3 hz4 hz5 hz6
      fin_cases i <;> simp [Fin.reduceEq] <;> linarith
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hv_eq : v = ∑ i : Fin 4, c i • basis42.equivFun (laplagneP4Hom i) := by
      have hsum : ∑ i : Fin 4, c i • laplagneP4Hom i = basis42.equivFun.symm v := by
        rw [← hc]
        exact (Finsupp.sum_fintype c (fun i a ↦ a • laplagneP4Hom i) (fun _ ↦ zero_smul ℝ _)).symm
      calc v = basis42.equivFun (basis42.equivFun.symm v) :=
            (basis42.equivFun.apply_symm_apply v).symm
        _ = basis42.equivFun (∑ i : Fin 4, c i • laplagneP4Hom i) := by rw [hsum]
        _ = ∑ i : Fin 4, c i • basis42.equivFun (laplagneP4Hom i) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    rw [hv_eq, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.mulVec_smul, laplagneMatrixA_mulVec_laplagneP4Hom i, smul_zero]

/-- Monomial weight function on `(Fin 4) →₀ ℕ` defining the supporting dual linear functional
$\ell_4 \in \Sigma_{4,4}^*$. -/
noncomputable def laplagneDualWeight4 (α : (Fin 4) →₀ ℕ) : ℝ :=
  if α 0 % 2 + α 1 % 2 + α 2 % 2 + α 3 % 2 = 0 then 6
  else if α 0 % 2 + α 1 % 2 + α 2 % 2 + α 3 % 2 = 4 then 1
  else if α 3 % 2 = 1 then 1
  else -1

/-- Definitional formula for `laplagneDualWeight4`. -/
theorem laplagneDualWeight4_def (α : (Fin 4) →₀ ℕ) :
    laplagneDualWeight4 α =
      (if α 0 % 2 + α 1 % 2 + α 2 % 2 + α 3 % 2 = 0 then 6
       else if α 0 % 2 + α 1 % 2 + α 2 % 2 + α 3 % 2 = 4 then 1
       else if α 3 % 2 = 1 then 1
       else -1) := rfl

/-- The supporting linear functional `laplagneDualForm4` on `homogeneousSubmodule (Fin 4) ℝ 4`
induced by `laplagneDualWeight4`. -/
noncomputable def laplagneDualForm4 : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4) :=
  ∑ s : {s : (Fin 4) →₀ ℕ // s.degree = 4},
    laplagneDualWeight4 s.1 • (TauCeti.homogeneousCoeffCLM 4 s.1).toLinearMap

/-- On any homogeneous polynomial $f \in H_{4,4}$, `laplagneDualForm4 f` equals the weighted sum
of its degree-4 monomial coefficients. -/
theorem laplagneDualForm4_apply (f : homogeneousSubmodule (Fin 4) ℝ 4) :
    laplagneDualForm4 f =
      ∑ s : {s : (Fin 4) →₀ ℕ // s.degree = 4},
        laplagneDualWeight4 s.1 * (f : MvPolynomial (Fin 4) ℝ).coeff s.1 := by
  simp [laplagneDualForm4]

/-- Evaluating `laplagneDualForm4` on a monomial $x^\alpha$ ($\deg \alpha = 4$) gives
`laplagneDualWeight4 α`. -/
theorem laplagneDualForm4_monomial {α : (Fin 4) →₀ ℕ} (hα : α.degree = 4) :
    laplagneDualForm4
      ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ =
      laplagneDualWeight4 α := by
  rw [laplagneDualForm4_apply]
  have heq : (⟨α, hα⟩ : {s : (Fin 4) →₀ ℕ // s.degree = 4}) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨α, hα⟩]
  · simp [coeff_monomial]
  · intro s _ hne
    have hsne : α ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
    simp [coeff_monomial, hsne]
  · intro h; exact absurd heq h

private def monom42Coord (i : Fin 10) (k : Fin 4) : ℕ :=
  match i, k with
  | 0, 0 => 2 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 3 => 1 | 4, 1 => 2 | 5, 1 => 1 | 5, 2 => 1
  | 6, 1 => 1 | 6, 3 => 1 | 7, 2 => 2 | 8, 2 => 1 | 8, 3 => 1
  | 9, 3 => 2 | _, _ => 0

private lemma monom42Exp_apply (i : Fin 10) (k : Fin 4) :
    monom42Exp i k = monom42Coord i k := by
  fin_cases i <;> fin_cases k <;> simp [monom42Exp, monom42Coord]

private def laplagneDualWeight4Int (i j : Fin 10) : ℤ :=
  let p := (monom42Coord i 0 + monom42Coord j 0) % 2 +
           (monom42Coord i 1 + monom42Coord j 1) % 2 +
           (monom42Coord i 2 + monom42Coord j 2) % 2 +
           (monom42Coord i 3 + monom42Coord j 3) % 2
  if p = 0 then 6
  else if p = 4 then 1
  else if (monom42Coord i 3 + monom42Coord j 3) % 2 = 1 then 1
  else -1

private lemma laplagneDualWeight4_add_monom42Exp (i j : Fin 10) :
    laplagneDualWeight4 (monom42Exp i + monom42Exp j) = laplagneMatrixA i j := by
  rw [laplagneMatrixA_eq_intCast]
  have hcast : laplagneDualWeight4 (monom42Exp i + monom42Exp j) =
      (laplagneDualWeight4Int i j : ℝ) := by
    simp only [laplagneDualWeight4, laplagneDualWeight4Int, Finsupp.add_apply, monom42Exp_apply]
    split_ifs <;> norm_num
  rw [hcast]
  have hdec : ∀ a b : Fin 10, laplagneDualWeight4Int a b = laplagneMatrixAInt a b := by decide
  exact congrArg Int.cast (hdec i j)

/-- The Gram matrix of `sosDualBilinForm laplagneDualForm4` in `basis42` is `laplagneMatrixA`. -/
theorem toMatrix_sosDualBilinForm_laplagneDualForm4 :
    LinearMap.BilinForm.toMatrix basis42 (sosDualBilinForm laplagneDualForm4) =
      laplagneMatrixA := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, sosDualBilinForm_apply]
  have hdeg4 : (monom42Exp i + monom42Exp j).degree = 4 := by
    rw [map_add, monom42Exp_degree, monom42Exp_degree]
  have hmul :
      (⟨(basis42 i : MvPolynomial (Fin 4) ℝ) * (basis42 j : MvPolynomial (Fin 4) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (basis42 i) (basis42 j)⟩ :
        homogeneousSubmodule (Fin 4) ℝ 4) =
      ⟨monomial (monom42Exp i + monom42Exp j) 1,
        (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hdeg4)⟩ := by
    apply Subtype.ext
    simp [coe_basis42_apply]
  rw [hmul, laplagneDualForm4_monomial hdeg4]
  exact laplagneDualWeight4_add_monom42Exp i j

/-- `laplagneDualForm4` lies in the dual SOS cone $\Sigma_{4,4}^*$. -/
theorem laplagneDualForm4_mem_dualSOSCone :
    laplagneDualForm4 ∈ dualSOSCone (Fin 4) 2 :=
  (mem_dualSOSCone_iff_posSemidef_toMatrix basis42).mpr
    (toMatrix_sosDualBilinForm_laplagneDualForm4 ▸ laplagneMatrixA_posSemidef)

/-- `laplagneDualForm4` is nonzero. -/
theorem laplagneDualForm4_ne_zero : laplagneDualForm4 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 0 0)
    toMatrix_sosDualBilinForm_laplagneDualForm4
  rw [h0] at h1
  simp [laplagneMatrixA, isPureSqIdx42] at h1

/-- `laplagneDualForm4` annihilates `laplagneG4Hom`. -/
theorem laplagneDualForm4_apply_laplagneG4 :
    laplagneDualForm4 laplagneG4Hom = 0 := by
  have hg_eq : laplagneG4Hom =
      ∑ i : Fin 4, ⟨(laplagneP4Hom i : MvPolynomial (Fin 4) ℝ) *
        (laplagneP4Hom i : MvPolynomial (Fin 4) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (laplagneP4Hom i) (laplagneP4Hom i)⟩ := by
    apply Subtype.ext
    simp [laplagneG4Hom, laplagneG4, laplagneP4Hom, sq]
  rw [hg_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change sosDualBilinForm laplagneDualForm4 (laplagneP4Hom i) (laplagneP4Hom i) = 0
  rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basis42,
    toMatrix_sosDualBilinForm_laplagneDualForm4, ← Module.Basis.equivFun_apply]
  have hker : laplagneMatrixA.mulVec (basis42.equivFun (laplagneP4Hom i)) = 0 :=
    (laplagneMatrixA_mulVec_eq_zero_iff _).mpr <| by
      rw [basis42.equivFun.symm_apply_apply]
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [hker, dotProduct_zero]

/-- `laplagneG4Hom` lies in the topological boundary (`frontier`) of
`homogeneousSOSCone (Fin 4) 2`. -/
theorem laplagneG4Hom_mem_frontier_homogeneousSOSCone :
    laplagneG4Hom ∈
      frontier (homogeneousSOSCone (Fin 4) 2 : Set (homogeneousSubmodule (Fin 4) ℝ 4)) :=
  mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone
    laplagneG4Hom_mem_homogeneousSOSCone
    laplagneDualForm4_mem_dualSOSCone
    laplagneDualForm4_ne_zero
    laplagneDualForm4_apply_laplagneG4

end DualMatrix4

/-! ### 4. Orthogonal uniqueness of the SOS decomposition of $g_4$ -/

section Uniqueness4

/-- Every polynomial `q i` in any SOS decomposition `laplagneG4 = ∑ i : Fin k, q i ^ 2` belongs to
the real span $\langle p_1, p_2, p_3, p_4 \rangle_{\mathbb{R}}$. -/
theorem mem_span_laplagneP4_of_sum_sq_eq {k : ℕ} {q : Fin k → MvPolynomial (Fin 4) ℝ}
    (hsum : laplagneG4 = ∑ i, q i ^ 2) (i : Fin k) :
    q i ∈ Submodule.span ℝ (Set.range laplagneP4) := by
  have hker : laplagneMatrixA.mulVec
      (basis42.equivFun ⟨q i, (mem_homogeneousSubmodule 2 _).mpr
        (isHomogeneous_of_fin_sum_sq_eq isHomogeneous_laplagneG4 hsum i)⟩) = 0 := by
    rw [← toMatrix_sosDualBilinForm_laplagneDualForm4]
    exact toMatrix_sosDualBilinForm_mulVec_eq_zero_of_fin_sum_sq_eq basis42
      laplagneDualForm4_mem_dualSOSCone laplagneDualForm4_apply_laplagneG4 hsum i
  have hmemHom := (laplagneMatrixA_mulVec_eq_zero_iff _).mp hker
  rw [basis42.equivFun.symm_apply_apply, Finsupp.mem_span_range_iff_exists_finsupp] at hmemHom
  obtain ⟨c, hc⟩ := hmemHom
  have hval : q i = ∑ j : Fin 4, c j • laplagneP4 j := by
    have h1 := congrArg Subtype.val hc
    rw [Finsupp.sum_fintype c (fun j a ↦ a • laplagneP4Hom j) (fun _ ↦ zero_smul ℝ _),
      Submodule.coe_sum] at h1
    exact h1.symm
  rw [hval]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Linear independence of the 10 symmetric pairwise products $p_j p_k$ ($1 \le j \le k \le 4$) in
$\mathbb{R}[x_1, x_2, x_3, x_4]$: any symmetric $4 \times 4$ matrix $M$ satisfying
$\sum_{j, k} M_{jk} p_j p_k = 0$ is identically zero. -/
theorem eq_zero_of_sum_mul_laplagneP4_eq_zero {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm)
    (hsum : ∑ j : Fin 4, ∑ k : Fin 4, M j k • (laplagneP4 j * laplagneP4 k) = 0) :
    M = 0 := by
  have hev : ∀ x : Fin 4 → ℝ,
      ∑ j : Fin 4, ∑ k : Fin 4, M j k * (eval x (laplagneP4 j) * eval x (laplagneP4 k)) = 0 :=
    fun x ↦ by
      have h := congrArg (eval x) hsum
      simpa [map_sum, smul_eq_C_mul, map_mul, eval_C] using h
  have z1000 := hev ![1, 0, 0, 0]; have z0100 := hev ![0, 1, 0, 0]
  have z0010 := hev ![0, 0, 1, 0]; have z0001 := hev ![0, 0, 0, 1]
  have z1100 := hev ![1, 1, 0, 0]; have z1m100 := hev ![1, -1, 0, 0]
  have z1010 := hev ![1, 0, 1, 0]; have z10m10 := hev ![1, 0, -1, 0]
  have z0110 := hev ![0, 1, 1, 0]; have z01m10 := hev ![0, 1, -1, 0]
  have z1110 := hev ![1, 1, 1, 0]; have z1001 := hev ![1, 0, 0, 1]
  simp [Fin.sum_univ_four, laplagneP4_def, hM.apply 0 1, hM.apply 0 2, hM.apply 0 3,
    hM.apply 1 2, hM.apply 1 3, hM.apply 2 3] at z1000 z0100 z0010 z0001 z1100 z1m100
  simp [Fin.sum_univ_four, laplagneP4_def, hM.apply 0 1, hM.apply 0 2, hM.apply 0 3,
    hM.apply 1 2, hM.apply 1 3, hM.apply 2 3] at z1010 z10m10 z0110 z01m10 z1110 z1001
  norm_num at z1000 z0100 z0010 z0001 z1100 z1m100 z1010 z10m10 z0110 z01m10 z1110 z1001
  have h11 : M 1 1 = 0 := (by linarith); have h22 : M 2 2 = 0 := (by linarith)
  have h12 : M 1 2 = 0 := (by linarith); have h33 : M 3 3 = 0 := (by linarith)
  have h00 : M 0 0 = 0 := (by linarith); have h01 : M 0 1 = 0 := (by linarith)
  have h02 : M 0 2 = 0 := (by linarith); have h03 : M 0 3 = 0 := (by linarith)
  have h13 : M 1 3 = 0 := (by linarith); have h23 : M 2 3 = 0 := (by linarith)
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [hM.apply 0 1, hM.apply 0 2, hM.apply 0 3, hM.apply 1 2, hM.apply 1 3, hM.apply 2 3,
      h00, h11, h22, h33, h01, h02, h03, h12, h13, h23]

/-- Gram matrix rigidity for `laplagneG4`: in any finite sum-of-squares decomposition
`laplagneG4 = ∑ i : Fin t, q i ^ 2`, writing `q i = ∑ j : Fin 4, A i j • laplagneP4 j` gives
`Aᵀ * A = 1`. -/
theorem transpose_mul_self_eq_one_of_sum_sq_laplagneG4 {t : ℕ}
    {q : Fin t → MvPolynomial (Fin 4) ℝ} (hsum : laplagneG4 = ∑ i, q i ^ 2) :
    ∃ A : Matrix (Fin t) (Fin 4) ℝ,
      (∀ i, q i = ∑ j : Fin 4, A i j • laplagneP4 j) ∧ Aᵀ * A = 1 := by
  have hex : ∀ i : Fin t, ∃ l : Fin 4 →₀ ℝ, Finsupp.linearCombination ℝ laplagneP4 l = q i := by
    intro i
    have hmem : q i ∈ Submodule.span ℝ (laplagneP4 '' Set.univ) := by
      rw [Set.image_univ]; exact mem_span_laplagneP4_of_sum_sq_eq hsum i
    obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem
    exact ⟨l, hl⟩
  choose l hl using hex
  let A : Matrix (Fin t) (Fin 4) ℝ := Matrix.of fun i j ↦ l i j
  have hq_eq : ∀ i : Fin t, q i = ∑ j : Fin 4, A i j • laplagneP4 j := fun i ↦ by
    rw [← hl i, Finsupp.linearCombination_apply]
    simpa only [A, Matrix.of_apply] using
      Finsupp.sum_fintype (l i) (fun j a ↦ a • laplagneP4 j) (fun _ ↦ zero_smul ℝ _)
  refine ⟨A, hq_eq, ?_⟩
  have hgram : ∑ j : Fin 4, ∑ k : Fin 4,
      ((Aᵀ * A - (1 : Matrix (Fin 4) (Fin 4) ℝ)) j k) • (laplagneP4 j * laplagneP4 k) = 0 := by
    have h1 : ∑ i : Fin t, q i ^ 2 =
        ∑ j : Fin 4, ∑ k : Fin 4, (Aᵀ * A) j k • (laplagneP4 j * laplagneP4 k) := by
      calc ∑ i : Fin t, q i ^ 2
          = ∑ i : Fin t, (∑ j : Fin 4, A i j • laplagneP4 j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq i]
        _ = ∑ i : Fin t, ∑ j : Fin 4, ∑ k : Fin 4,
              (A i j * A i k) • (laplagneP4 j * laplagneP4 k) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_smul_comm, mul_smul]
        _ = ∑ j : Fin 4, ∑ k : Fin 4, (Aᵀ * A) j k • (laplagneP4 j * laplagneP4 k) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_smul]; simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h2 : laplagneG4 =
        ∑ j : Fin 4, ∑ k : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) j k •
          (laplagneP4 j * laplagneP4 k) := by
      rw [laplagneG4_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiff : ∑ j : Fin 4, ∑ k : Fin 4, (Aᵀ * A) j k • (laplagneP4 j * laplagneP4 k) -
        ∑ j : Fin 4, ∑ k : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) j k •
          (laplagneP4 j * laplagneP4 k) = 0 := by
      rw [← h1, ← h2, ← hsum, sub_self]
    simpa only [← Finset.sum_sub_distrib, Matrix.sub_apply, sub_smul] using hdiff
  have hsymm : (Aᵀ * A - 1).IsSymm := by
    ext j k
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_comm, eq_comm]
  exact sub_eq_zero.mp (eq_zero_of_sum_mul_laplagneP4_eq_zero hsymm hgram)

/-- Every 4-square decomposition `laplagneG4 = ∑ i : Fin 4, q i ^ 2` is related to `laplagneP4`
by an orthogonal matrix `A ∈ Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem orthogonalGroup_of_four_sum_sq_eq {q : Fin 4 → MvPolynomial (Fin 4) ℝ}
    (hsum : laplagneG4 = ∑ i, q i ^ 2) :
    ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ,
      ∀ i, q i = ∑ j : Fin 4, A i j • laplagneP4 j := by
  obtain ⟨A, hq_eq, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG4 hsum
  exact ⟨A, (Matrix.mem_orthogonalGroup_iff' _ _).mpr hATA, hq_eq⟩

/-- The quartic form `laplagneG4` cannot be decomposed as a sum of 3 squares. -/
theorem not_hasSOSLengthAtMost_three_laplagneG4 : ¬ HasSOSLengthAtMost 3 laplagneG4 := by
  rintro ⟨q, hsum⟩
  obtain ⟨A, -, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG4 hsum
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    intro v w hvw
    have hker : A.mulVec (v - w) = 0 := by
      change Matrix.mulVecLin A (v - w) = 0; rw [map_sub, hvw, sub_self]
    have hzero : v - w = 0 := by
      calc v - w = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (v - w) := (Matrix.one_mulVec _).symm
        _ = (Aᵀ * A).mulVec (v - w) := by rw [hATA]
        _ = Aᵀ.mulVec (A.mulVec (v - w)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hzero
  have hle : Module.finrank ℝ (Fin 4 → ℝ) ≤ Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [← LinearMap.finrank_range_of_inj hinj]; exact Submodule.finrank_le _
  simp at hle

/-- The Gram spectrahedron of `laplagneG4Hom` with respect to `basis42` is a singleton: the
positive semidefinite Gram matrix representation of `laplagneG4` is unique. -/
theorem existsUnique_mem_gramSpectrahedron_laplagneG4 :
    ∃! A : Matrix (Fin 10) (Fin 10) ℝ, A ∈ gramSpectrahedron basis42 laplagneG4Hom := by
  let P : Matrix (Fin 4) (Fin 10) ℝ := Matrix.of fun i j ↦ basis42.repr (laplagneP4Hom i) j
  have hP_row : ∀ i : Fin 4,
      ∑ j : Fin 10, P i j • (basis42 j : MvPolynomial (Fin 4) ℝ) = laplagneP4 i := fun i ↦ by
    have hrepr := congrArg Subtype.val (basis42.sum_repr (laplagneP4Hom i))
    simpa only [P, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      laplagneP4Hom] using hrepr
  have hP_mem : Pᴴ * P ∈ gramSpectrahedron basis42 laplagneG4Hom := by
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self P, Subtype.ext ?_⟩
    rw [homogeneousGramMap_conjTranspose_mul_self]
    change ∑ i : Fin 4, (∑ j : Fin 10, P i j • (basis42 j : MvPolynomial (Fin 4) ℝ)) ^ 2 =
      laplagneG4
    rw [laplagneG4_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hP_row i]
  refine ⟨Pᴴ * P, hP_mem, fun G ⟨hG_psd, hG_map⟩ ↦ ?_⟩
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG_psd
  let q : Fin 10 → MvPolynomial (Fin 4) ℝ :=
    fun k ↦ ∑ j : Fin 10, B k j • (basis42 j : MvPolynomial (Fin 4) ℝ)
  have hsum : laplagneG4 = ∑ k : Fin 10, q k ^ 2 := by
    have hval := congrArg Subtype.val hG_map
    rw [homogeneousGramMap_conjTranspose_mul_self] at hval; exact hval.symm
  obtain ⟨A, hq_eq, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG4 hsum
  have hB_eq : B = A * P := by
    ext k j
    have hcomb : ∑ l : Fin 10, B k l • basis42 l = ∑ l : Fin 10, (A * P) k l • basis42 l := by
      apply Subtype.ext; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      calc ∑ l : Fin 10, B k l • (basis42 l : MvPolynomial (Fin 4) ℝ)
          = ∑ i : Fin 4, A k i • laplagneP4 i := hq_eq k
        _ = ∑ i : Fin 4, A k i • ∑ l : Fin 10, P i l • (basis42 l : MvPolynomial (Fin 4) ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hP_row i]
        _ = ∑ l : Fin 10, (A * P) k l • (basis42 l : MvPolynomial (Fin 4) ℝ) := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
    have hrepr := congrArg (fun x ↦ basis42.repr x j) hcomb
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using hrepr
  rw [hB_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ A P, hATA, Matrix.one_mul]

end Uniqueness4

end Papers.arxiv_2306_05959
