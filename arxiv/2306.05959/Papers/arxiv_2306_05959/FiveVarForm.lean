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

public import Papers.arxiv_2306_05959.FourVarForm

/-!
# The Five-Variable Eight-Square Form and Its Supporting Dual Family

This module formalizes Example 2.2, Remark 2.3, and the first half of
Proposition 2.5 (the 2-dimensional family of supporting dual matrices $\Qmat(t_1, t_2)$ and span
confinement $\langle p_1, \dots, p_8 \rangle_{\mathbb{R}}$) of `arXiv:2306.05959v1`:

1. **Ordered monomial basis of $H_{5,2}$**: `basis52` indexing the 15 degree-2 monomials in 5
   variables in the order
   $(x_1^2, x_1 x_2, x_1 x_3, x_1 x_4, x_2^2, x_2 x_3, x_2 x_4, x_3^2, x_3 x_4, x_4^2,
   x_1 x_5, x_2 x_5, x_3 x_5, x_4 x_5, x_5^2)$.
2. **Eight-square form $g \in \Sigma_{5,4}$**: `laplagneP5` ($p_1, \dots, p_8$) and `laplagneG5`
   ($g = \sum_{i=1}^8 p_i^2$), linear independence of `laplagneP5`, and absence of $x_5^4$ in $g$
   and $x_5^2$ in every SOS summand of $g$ (`coeff_x5_sq_eq_zero_of_sum_sq_eq`, Remark 2.3).
3. **Two-dimensional family of supporting dual forms $\Qmat(t_1, t_2)$**: `laplagneMatrixQ` and
   `laplagneDualForm5`, positive semidefiniteness for $t_1, t_2 \ge 0$, boundary membership
   $g \in \partial \Sigma_{5,4}$, exact kernel $\ker \Qmat(1, 1) = \langle p_1, \dots, p_8
   \rangle_{\mathbb{R}}$, and span confinement (`mem_span_laplagneP5_of_sum_sq_eq`).

## Main declarations

* `Papers.arxiv_2306_05959.basis52`.
* `Papers.arxiv_2306_05959.laplagneP5`, `Papers.arxiv_2306_05959.laplagneG5`,
  `Papers.arxiv_2306_05959.laplagneG5Hom`,
  `Papers.arxiv_2306_05959.linearIndependent_laplagneP5`,
  `Papers.arxiv_2306_05959.laplagneG5_hasSOSLengthAtMost_eight`.
* `Papers.arxiv_2306_05959.laplagneMatrixQ`, `Papers.arxiv_2306_05959.laplagneDualForm5`,
  `Papers.arxiv_2306_05959.laplagneMatrixQ_one_one_mulVec_eq_zero_iff`,
  `Papers.arxiv_2306_05959.mem_span_laplagneP5_of_sum_sq_eq`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Section 2.1, Example 2.2 (`\label{ex:54sumOf8}`, lines 257–263):
  `laplagneP5`, `laplagneP5_def`, `isHomogeneous_laplagneP5`, `laplagneP5Hom`,
  `linearIndependent_laplagneP5`, `laplagneG5`, `laplagneG5_def`, `isHomogeneous_laplagneG5`,
  `laplagneG5Hom`, `laplagneG5_hasSOSLengthAtMost_eight`, `laplagneG5Hom_mem_homogeneousSOSCone`.
* Section 2.1, Remark 2.3 (lines 265–266):
  `coeff_x5_pow_four_laplagneG5`, `coeff_x5_sq_eq_zero_of_sum_sq_eq`.
* Section 2.1, Proposition 2.5 first part (lines 291–349):
  `monom52Exp`, `equivMonomial52`, `basis52`, `laplagneMatrixQ`, `laplagneMatrixQ_isSymm`,
  `laplagneMatrixQ_posSemidef`, `laplagneMatrixQ_one_one_mulVec_eq_zero_iff`,
  `laplagneDualWeight5`, `laplagneDualForm5`, `toMatrix_sosDualBilinForm_laplagneDualForm5`,
  `laplagneDualForm5_mem_dualSOSCone`, `laplagneDualForm5_apply_laplagneG5`,
  `laplagneG5Hom_mem_frontier_homogeneousSOSCone`, `mem_span_laplagneP5_of_sum_sq_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

private lemma sum_univ_fifteen {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) :
    ∑ i : Fin 15, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-! ### 1. Ordered monomial basis of $H_{5,2}$ -/

section Basis52

/-- The 15 degree-2 monomial exponents in 5 variables ordered as
$(x_1^2, x_1 x_2, x_1 x_3, x_1 x_4, x_2^2, x_2 x_3, x_2 x_4, x_3^2, x_3 x_4, x_4^2,
x_1 x_5, x_2 x_5, x_3 x_5, x_4 x_5, x_5^2)$. -/
noncomputable def monom52Exp : Fin 15 → (Fin 5) →₀ ℕ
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
  | 10 => Finsupp.single 0 1 + Finsupp.single 4 1
  | 11 => Finsupp.single 1 1 + Finsupp.single 4 1
  | 12 => Finsupp.single 2 1 + Finsupp.single 4 1
  | 13 => Finsupp.single 3 1 + Finsupp.single 4 1
  | 14 => Finsupp.single 4 2

/-- Every exponent in `monom52Exp` has total degree 2. -/
theorem monom52Exp_degree (i : Fin 15) : (monom52Exp i).degree = 2 := by
  fin_cases i <;> simp [monom52Exp, map_add]

/-- Inverse map from degree-2 monomial exponents in 5 variables to `Fin 15`. -/
noncomputable def invMonom52Exp (s : {s : (Fin 5) →₀ ℕ // s.degree = 2}) : Fin 15 :=
  if s.1 0 = 2 then 0
  else if s.1 0 = 1 ∧ s.1 1 = 1 then 1
  else if s.1 0 = 1 ∧ s.1 2 = 1 then 2
  else if s.1 0 = 1 ∧ s.1 3 = 1 then 3
  else if s.1 1 = 2 then 4
  else if s.1 1 = 1 ∧ s.1 2 = 1 then 5
  else if s.1 1 = 1 ∧ s.1 3 = 1 then 6
  else if s.1 2 = 2 then 7
  else if s.1 2 = 1 ∧ s.1 3 = 1 then 8
  else if s.1 3 = 2 then 9
  else if s.1 0 = 1 ∧ s.1 4 = 1 then 10
  else if s.1 1 = 1 ∧ s.1 4 = 1 then 11
  else if s.1 2 = 1 ∧ s.1 4 = 1 then 12
  else if s.1 3 = 1 ∧ s.1 4 = 1 then 13
  else 14

/-- Left-inverse property of `invMonom52Exp`. -/
theorem invMonom52Exp_monom52Exp (i : Fin 15) :
    invMonom52Exp ⟨monom52Exp i, monom52Exp_degree i⟩ = i := by
  fin_cases i <;> simp [invMonom52Exp, monom52Exp]

/-- Right-inverse property of `invMonom52Exp`. -/
theorem monom52Exp_invMonom52Exp (s : {s : (Fin 5) →₀ ℕ // s.degree = 2}) :
    (⟨monom52Exp (invMonom52Exp s), monom52Exp_degree (invMonom52Exp s)⟩ :
      {s : (Fin 5) →₀ ℕ // s.degree = 2}) = s := by
  rcases s with ⟨s, hs⟩
  have hsum : s 0 + s 1 + s 2 + s 3 + s 4 = 2 := by
    have hd : s.sum (fun _ e ↦ e) = 2 := hs
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
    simpa [Fin.sum_univ_succ, add_assoc] using hd
  have h0 : s 0 ≤ 2 := by omega
  have h1 : s 1 ≤ 2 := by omega
  have h2 : s 2 ≤ 2 := by omega
  have h3 : s 3 ≤ 2 := by omega
  have h4 : s 4 ≤ 2 := by omega
  ext k
  interval_cases h0v : s 0 <;> interval_cases h1v : s 1 <;>
    interval_cases h2v : s 2 <;> interval_cases h3v : s 3 <;>
    interval_cases h4v : s 4 <;>
    try omega
  all_goals
    fin_cases k <;> simp [invMonom52Exp, monom52Exp, h0v, h1v, h2v, h3v, h4v]

/-- Bijection between `Fin 15` and the degree-2 monomial exponents in 5 variables. -/
noncomputable def equivMonomial52 : Fin 15 ≃ {s : (Fin 5) →₀ ℕ // s.degree = 2} where
  toFun i := ⟨monom52Exp i, monom52Exp_degree i⟩
  invFun := invMonom52Exp
  left_inv := invMonom52Exp_monom52Exp
  right_inv := monom52Exp_invMonom52Exp

/-- The ordered monomial basis of `homogeneousSubmodule (Fin 5) ℝ 2`. -/
noncomputable def basis52 : Module.Basis (Fin 15) ℝ (homogeneousSubmodule (Fin 5) ℝ 2) :=
  (TauCeti.homogeneousMonomialBasis (σ := Fin 5) (R := ℝ) 2).reindex equivMonomial52.symm

@[simp]
theorem coe_basis52_apply (i : Fin 15) :
    (basis52 i : MvPolynomial (Fin 5) ℝ) = monomial (monom52Exp i) 1 := by
  simp [basis52, equivMonomial52, TauCeti.coe_homogeneousMonomialBasis]

private lemma monomial_single_two_5 {σ : Type*} (a : σ) :
    (monomial (Finsupp.single a 2) (1 : ℝ) : MvPolynomial σ ℝ) = X a ^ 2 := by
  rw [X_pow_eq_monomial]

private lemma monomial_single_add_single_5 {σ : Type*} (a b : σ) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℝ) : MvPolynomial σ ℝ) =
      X a * X b := by
  rw [← pow_one (X a), ← pow_one (X b), X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

/-- Explicit polynomial expressions for the 15 basis elements of `basis52`. -/
theorem basis52_poly_eq (i : Fin 15) :
    (basis52 i : MvPolynomial (Fin 5) ℝ) =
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
      | 9 => X 3 ^ 2
      | 10 => X 0 * X 4
      | 11 => X 1 * X 4
      | 12 => X 2 * X 4
      | 13 => X 3 * X 4
      | 14 => X 4 ^ 2 := by
  fin_cases i <;>
    simp only [coe_basis52_apply, monom52Exp, monomial_single_two_5, monomial_single_add_single_5]

end Basis52

/-! ### 2. The eight quadratic forms $p_1, \dots, p_8$ and quartic form $g$ -/

section FiveVarExample

/-- The eight quadratic forms $p_1, \dots, p_8 \in \mathbb{R}[x_1, \dots, x_5]$ obtained by
extending the four-variable generators with $x_1 x_5, x_2 x_5, x_3 x_5, x_4 x_5$. -/
noncomputable def laplagneP5 : Fin 8 → MvPolynomial (Fin 5) ℝ
  | 0 => X 0 ^ 2 - X 3 ^ 2
  | 1 => X 1 ^ 2 - X 3 ^ 2
  | 2 => X 2 ^ 2 - X 3 ^ 2
  | 3 => -X 0 ^ 2 - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3
  | 4 => X 0 * X 4
  | 5 => X 1 * X 4
  | 6 => X 2 * X 4
  | 7 => X 3 * X 4

/-- Definitional formula for `laplagneP5`. -/
theorem laplagneP5_def :
    laplagneP5 = fun
      | (0 : Fin 8) => X 0 ^ 2 - X 3 ^ 2
      | 1 => X 1 ^ 2 - X 3 ^ 2
      | 2 => X 2 ^ 2 - X 3 ^ 2
      | 3 => -X 0 ^ 2 - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3
      | 4 => X 0 * X 4
      | 5 => X 1 * X 4
      | 6 => X 2 * X 4
      | 7 => X 3 * X 4 :=
  rfl

/-- Each generator `laplagneP5 i` is homogeneous of degree 2. -/
theorem isHomogeneous_laplagneP5 (i : Fin 8) : (laplagneP5 i).IsHomogeneous 2 := by
  fin_cases i
  · exact (isHomogeneous_X_pow (0 : Fin 5) 2).sub (isHomogeneous_X_pow 3 2)
  · exact (isHomogeneous_X_pow (1 : Fin 5) 2).sub (isHomogeneous_X_pow 3 2)
  · exact (isHomogeneous_X_pow (2 : Fin 5) 2).sub (isHomogeneous_X_pow 3 2)
  · have h00 : (-X (0 : Fin 5) ^ 2 : MvPolynomial (Fin 5) ℝ).IsHomogeneous 2 :=
      (isHomogeneous_X_pow (0 : Fin 5) 2).neg
    have h01 := (isHomogeneous_X ℝ (0 : Fin 5)).mul (isHomogeneous_X ℝ 1)
    have h02 := (isHomogeneous_X ℝ (0 : Fin 5)).mul (isHomogeneous_X ℝ 2)
    have h03 := (isHomogeneous_X ℝ (0 : Fin 5)).mul (isHomogeneous_X ℝ 3)
    have h12 := (isHomogeneous_X ℝ (1 : Fin 5)).mul (isHomogeneous_X ℝ 2)
    have h13 := (isHomogeneous_X ℝ (1 : Fin 5)).mul (isHomogeneous_X ℝ 3)
    have h23 := (isHomogeneous_X ℝ (2 : Fin 5)).mul (isHomogeneous_X ℝ 3)
    simpa only [laplagneP5] using
      ((((((h00.sub h01).sub h02).add h03).sub h12).add h13).add h23)
  · exact (isHomogeneous_X ℝ (0 : Fin 5)).mul (isHomogeneous_X ℝ 4)
  · exact (isHomogeneous_X ℝ (1 : Fin 5)).mul (isHomogeneous_X ℝ 4)
  · exact (isHomogeneous_X ℝ (2 : Fin 5)).mul (isHomogeneous_X ℝ 4)
  · exact (isHomogeneous_X ℝ (3 : Fin 5)).mul (isHomogeneous_X ℝ 4)

/-- `laplagneP5 i` bundled in `homogeneousSubmodule (Fin 5) ℝ 2`. -/
noncomputable def laplagneP5Hom (i : Fin 8) : homogeneousSubmodule (Fin 5) ℝ 2 :=
  ⟨laplagneP5 i, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_laplagneP5 i)⟩

/-- Coordinate expansions of `laplagneP5Hom` in `basis52`. -/
theorem laplagneP5Hom_eq_basis52 :
    (laplagneP5Hom 0 = basis52 0 - basis52 9) ∧
    (laplagneP5Hom 1 = basis52 4 - basis52 9) ∧
    (laplagneP5Hom 2 = basis52 7 - basis52 9) ∧
    (laplagneP5Hom 3 = -basis52 0 - basis52 1 - basis52 2 + basis52 3 -
      basis52 5 + basis52 6 + basis52 8) ∧
    (laplagneP5Hom 4 = basis52 10) ∧
    (laplagneP5Hom 5 = basis52 11) ∧
    (laplagneP5Hom 6 = basis52 12) ∧
    (laplagneP5Hom 7 = basis52 13) := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq, Submodule.coe_sub]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq,
      Submodule.coe_add, Submodule.coe_sub, NegMemClass.coe_neg]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq]
  · simp only [laplagneP5Hom, laplagneP5, basis52_poly_eq]

/-- The eight quadratic generators `laplagneP5` are linearly independent over `ℝ`. -/
theorem linearIndependent_laplagneP5 : LinearIndependent ℝ laplagneP5 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h10 := congrArg (eval ![0, 1, 0, 0, 0]) hc
  have h20 := congrArg (eval ![0, 0, 1, 0, 0]) hc
  have h30 := congrArg (eval ![0, 1, 1, 0, 0]) hc
  have h00 := congrArg (eval ![1, 0, 0, 0, 0]) hc
  have h4 := congrArg (eval ![1, 0, 0, 0, 1]) hc
  have h5 := congrArg (eval ![0, 1, 0, 0, 1]) hc
  have h6 := congrArg (eval ![0, 0, 1, 0, 1]) hc
  have h7 := congrArg (eval ![0, 0, 0, 1, 1]) hc
  simp [Fin.sum_univ_eight, laplagneP5] at h00 h10 h20 h30 h4 h5 h6 h7
  have hc3 : c 3 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- The five-variable quartic sum-of-squares form $g = \sum_{i=1}^8 p_i^2$. -/
noncomputable def laplagneG5 : MvPolynomial (Fin 5) ℝ :=
  ∑ i : Fin 8, laplagneP5 i ^ 2

/-- Definitional formula for `laplagneG5`. -/
theorem laplagneG5_def : laplagneG5 = ∑ i : Fin 8, laplagneP5 i ^ 2 := rfl

/-- `laplagneG5` is homogeneous of degree 4. -/
theorem isHomogeneous_laplagneG5 : laplagneG5.IsHomogeneous 4 := by
  rw [laplagneG5_def]
  refine IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  rw [sq]
  exact (isHomogeneous_laplagneP5 i).mul (isHomogeneous_laplagneP5 i)

/-- `laplagneG5` bundled in `homogeneousSubmodule (Fin 5) ℝ 4`. -/
noncomputable def laplagneG5Hom : homogeneousSubmodule (Fin 5) ℝ 4 :=
  ⟨laplagneG5, (mem_homogeneousSubmodule 4 _).mpr isHomogeneous_laplagneG5⟩

/-- `laplagneG5` is a sum of 8 squares. -/
theorem laplagneG5_hasSOSLengthAtMost_eight : HasSOSLengthAtMost 8 laplagneG5 :=
  ⟨laplagneP5, rfl⟩

/-- `laplagneG5Hom` belongs to `homogeneousSOSCone (Fin 5) 2`. -/
theorem laplagneG5Hom_mem_homogeneousSOSCone :
    laplagneG5Hom ∈ homogeneousSOSCone (Fin 5) 2 :=
  laplagneG5_hasSOSLengthAtMost_eight.isSumSq

/-- The monomial $x_5^4$ has coefficient zero in `laplagneG5`. -/
theorem coeff_x5_pow_four_laplagneG5 :
    laplagneG5.coeff (Finsupp.single 4 4) = 0 := by
  have hev : eval ![0, 0, 0, 0, 1] laplagneG5 = laplagneG5.coeff (Finsupp.single 4 4) := by
    rw [eval_eq', Finset.sum_eq_single (Finsupp.single 4 4)]
    · simp [Finsupp.single_apply]
    · intro b hb hne
      have hdeg4 : b.degree = 4 := by
        rw [Finsupp.degree_eq_weight_one]
        exact isHomogeneous_laplagneG5 (mem_support_iff.mp hb)
      have hb4 : b 4 ≠ 4 := by
        intro h4
        apply hne
        ext k
        have hsum : b 0 + b 1 + b 2 + b 3 + b 4 = 4 := by
          have hd : b.sum (fun _ e ↦ e) = 4 := hdeg4
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
          simpa [Fin.sum_univ_succ, add_assoc] using hd
        fin_cases k <;> simp <;> omega
      have hex : ∃ k : Fin 5, k ≠ 4 ∧ b k ≠ 0 := by
        by_contra! hall
        have hsum : b 0 + b 1 + b 2 + b 3 + b 4 = 4 := by
          have hd : b.sum (fun _ e ↦ e) = 4 := hdeg4
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
          simpa [Fin.sum_univ_succ, add_assoc] using hd
        have h0 := hall 0 (by decide)
        have h1 := hall 1 (by decide)
        have h2 := hall 2 (by decide)
        have h3 := hall 3 (by decide)
        omega
      obtain ⟨k, hk4, hbk⟩ := hex
      rw [mul_eq_zero]
      right
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by fin_cases k <;> simp_all)
    · intro hnot
      simp [notMem_support_iff.mp hnot]
  rw [← hev]
  simp [laplagneG5, Fin.sum_univ_eight, laplagneP5]

/-- In every SOS decomposition `laplagneG5 = ∑ i, q i ^ 2`, each polynomial `q i` has zero
$x_5^2$ coefficient. -/
theorem coeff_x5_sq_eq_zero_of_sum_sq_eq {k : ℕ} {q : Fin k → MvPolynomial (Fin 5) ℝ}
    (hsum : laplagneG5 = ∑ i, q i ^ 2) (i : Fin k) :
    (q i).coeff (Finsupp.single 4 2) = 0 := by
  have h0 : eval ![0, 0, 0, 0, 1] laplagneG5 = 0 := by
    simp [laplagneG5, Fin.sum_univ_eight, laplagneP5]
  rw [hsum, map_sum] at h0
  have hsq0 : eval ![0, 0, 0, 0, 1] (q i) = 0 := by
    have hsq :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by rw [map_pow]; exact sq_nonneg _).mp h0
        i (Finset.mem_univ i)
    rw [map_pow] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hqi_hom : (q i).IsHomogeneous 2 :=
    isHomogeneous_of_fin_sum_sq_eq isHomogeneous_laplagneG5 hsum i
  have hev : eval ![0, 0, 0, 0, 1] (q i) = (q i).coeff (Finsupp.single 4 2) := by
    rw [eval_eq', Finset.sum_eq_single (Finsupp.single 4 2)]
    · simp [Finsupp.single_apply]
    · intro b hb hne
      have hdeg2 : b.degree = 2 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hqi_hom (mem_support_iff.mp hb)
      have hb4 : b 4 ≠ 2 := by
        intro h2
        apply hne
        ext r
        have hsum2 : b 0 + b 1 + b 2 + b 3 + b 4 = 2 := by
          have hd : b.sum (fun _ e ↦ e) = 2 := hdeg2
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
          simpa [Fin.sum_univ_succ, add_assoc] using hd
        fin_cases r <;> simp <;> omega
      have hex : ∃ r : Fin 5, r ≠ 4 ∧ b r ≠ 0 := by
        by_contra! hall
        have hsum2 : b 0 + b 1 + b 2 + b 3 + b 4 = 2 := by
          have hd : b.sum (fun _ e ↦ e) = 2 := hdeg2
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
          simpa [Fin.sum_univ_succ, add_assoc] using hd
        have h0' := hall 0 (by decide)
        have h1' := hall 1 (by decide)
        have h2' := hall 2 (by decide)
        have h3' := hall 3 (by decide)
        omega
      obtain ⟨r, hr4, hbr⟩ := hex
      rw [mul_eq_zero]
      right
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by fin_cases r <;> simp_all)
    · intro hnot
      simp [notMem_support_iff.mp hnot]
  rw [← hev, hsq0]

end FiveVarExample

/-! ### 3. The 2-parameter family of supporting matrices $\Qmat(t_1, t_2)$ -/

section DualMatrix5

/-- The $15 \times 15$ block-diagonal matrix
$\Qmat(t_1, t_2) = \mathrm{diag}(t_1 A, 0_{4 \times 4}, t_2)$ supporting `laplagneG5`. -/
def laplagneMatrixQ (t₁ t₂ : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 10 then
      if hj : j.1 < 10 then t₁ * laplagneMatrixA ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i.1 = 14 ∧ j.1 = 14 then t₂
    else 0

/-- `laplagneMatrixQ t₁ t₂` is symmetric for all `t₁, t₂ : ℝ`. -/
theorem laplagneMatrixQ_isSymm (t₁ t₂ : ℝ) : (laplagneMatrixQ t₁ t₂).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplagneMatrixQ, Matrix.of_apply]
  by_cases hi : i.1 < 10 <;> by_cases hj : j.1 < 10
  · simp [hi, hj, laplagneMatrixA_isSymm.apply]
  · simp [hi, hj, show i.1 ≠ 14 by omega]
  · simp [hi, hj, show j.1 ≠ 14 by omega]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases h14 : i.1 = 14 ∧ j.1 = 14
    · simp [h14]
    · have h14' : ¬ (j.1 = 14 ∧ i.1 = 14) := fun h ↦ h14 ⟨h.2, h.1⟩
      simp [h14, h14']

private lemma sum_univ_ten_5 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Quadratic form identity for `laplagneMatrixQ t₁ t₂`:
$v^T \Qmat(t_1, t_2) v = t_1 (v_{[0..9]}^T A v_{[0..9]}) + t_2 v_{14}^2$. -/
theorem dotProduct_laplagneMatrixQ_mulVec (t₁ t₂ : ℝ) (v : Fin 15 → ℝ) :
    v ⬝ᵥ (laplagneMatrixQ t₁ t₂).mulVec v =
      t₁ * ((fun i : Fin 10 ↦ v ⟨i.1, by omega⟩) ⬝ᵥ
        laplagneMatrixA.mulVec (fun i : Fin 10 ↦ v ⟨i.1, by omega⟩)) +
        t₂ * (v 14) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_fifteen, sum_univ_ten_5,
    laplagneMatrixQ, Matrix.of_apply]
  norm_num
  ring

/-- `laplagneMatrixQ t₁ t₂` is positive semidefinite whenever `0 ≤ t₁` and `0 ≤ t₂`. -/
theorem laplagneMatrixQ_posSemidef {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (laplagneMatrixQ t₁ t₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (laplagneMatrixQ_isSymm t₁ t₂), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_laplagneMatrixQ_mulVec]
  have hA := (Matrix.posSemidef_iff_dotProduct_mulVec.mp laplagneMatrixA_posSemidef).2
    (fun i : Fin 10 ↦ v ⟨i.1, by omega⟩)
  rw [star_trivial] at hA
  exact add_nonneg (mul_nonneg ht₁ hA) (mul_nonneg ht₂ (sq_nonneg _))

private def laplagneMatrixAInt5 (i j : Fin 10) : ℤ :=
  if i == j || (isPureSqIdx42 i && isPureSqIdx42 j) then 6
  else if isPureSqIdx42 i then offDiagSign42 j
  else if isPureSqIdx42 j then offDiagSign42 i
  else if offDiagSign42 i == offDiagSign42 j then -1
  else 1

private def laplagneMatrixQInt (t₁ t₂ : ℤ) (i j : Fin 15) : ℤ :=
  if hi : i.1 < 10 then
    if hj : j.1 < 10 then t₁ * laplagneMatrixAInt5 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
  else if i.1 = 14 ∧ j.1 = 14 then t₂
  else 0

private lemma laplagneMatrixA_eq_intCast5 (i j : Fin 10) :
    laplagneMatrixA i j = (laplagneMatrixAInt5 i j : ℝ) := by
  simp only [laplagneMatrixA_def, laplagneMatrixAInt5, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma laplagneMatrixQ_eq_linComb (t₁ t₂ : ℝ) (i j : Fin 15) :
    laplagneMatrixQ t₁ t₂ i j =
      t₁ * (laplagneMatrixQInt 1 0 i j : ℝ) + t₂ * (laplagneMatrixQInt 0 1 i j : ℝ) := by
  simp only [laplagneMatrixQ, laplagneMatrixQInt, Matrix.of_apply]
  split_ifs with hi hj h14 <;> simp [laplagneMatrixA_eq_intCast5]

private def laplagneP5CoeffInt (i : Fin 8) (j : Fin 15) : ℤ :=
  match i, j with
  | 0, 0 => 1 | 0, 9 => -1
  | 1, 4 => 1 | 1, 9 => -1
  | 2, 7 => 1 | 2, 9 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1 | 3, 5 => -1 | 3, 6 => 1 | 3, 8 => 1
  | 4, 10 => 1
  | 5, 11 => 1
  | 6, 12 => 1
  | 7, 13 => 1
  | _, _ => 0

private lemma equivFun_laplagneP5Hom_eq (i : Fin 8) (j : Fin 15) :
    basis52.equivFun (laplagneP5Hom i) j = (laplagneP5CoeffInt i j : ℝ) := by
  obtain ⟨hq0', hq1', hq2', hq3', hq4', hq5', hq6', hq7'⟩ := laplagneP5Hom_eq_basis52
  fin_cases i <;> fin_cases j <;>
    simp [hq0', hq1', hq2', hq3', hq4', hq5', hq6', hq7', laplagneP5CoeffInt]

private lemma laplagneMatrixQ_mulVec_laplagneP5Hom (t₁ t₂ : ℝ) (i : Fin 8) :
    (laplagneMatrixQ t₁ t₂).mulVec (basis52.equivFun (laplagneP5Hom i)) = 0 := by
  have hdec1 : ∀ a : Fin 8, ∀ r : Fin 15,
      ∑ j : Fin 15, laplagneMatrixQInt 1 0 r j * laplagneP5CoeffInt a j = 0 := by decide
  have hdec2 : ∀ a : Fin 8, ∀ r : Fin 15,
      ∑ j : Fin 15, laplagneMatrixQInt 0 1 r j * laplagneP5CoeffInt a j = 0 := by decide
  ext r
  simp only [Matrix.mulVec, dotProduct, laplagneMatrixQ_eq_linComb, equivFun_laplagneP5Hom_eq,
    Pi.zero_apply]
  have h1 :
      (∑ j : Fin 15, (laplagneMatrixQInt 1 0 r j : ℝ) * (laplagneP5CoeffInt i j : ℝ)) = 0 := by
    exact_mod_cast hdec1 i r
  have h2 :
      (∑ j : Fin 15, (laplagneMatrixQInt 0 1 r j : ℝ) * (laplagneP5CoeffInt i j : ℝ)) = 0 := by
    exact_mod_cast hdec2 i r
  calc ∑ j : Fin 15,
        (t₁ * (laplagneMatrixQInt 1 0 r j : ℝ) + t₂ * (laplagneMatrixQInt 0 1 r j : ℝ)) *
          (laplagneP5CoeffInt i j : ℝ)
      = t₁ * (∑ j : Fin 15, (laplagneMatrixQInt 1 0 r j : ℝ) * (laplagneP5CoeffInt i j : ℝ)) +
          t₂ * (∑ j : Fin 15, (laplagneMatrixQInt 0 1 r j : ℝ) * (laplagneP5CoeffInt i j : ℝ)) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = 0 := by rw [h1, h2]; ring

/-- The matrix kernel of `laplagneMatrixQ 1 1` corresponds under `basis52` to the real span
$\langle p_1, \dots, p_8 \rangle_{\mathbb{R}}$. -/
theorem laplagneMatrixQ_one_one_mulVec_eq_zero_iff (v : Fin 15 → ℝ) :
    (laplagneMatrixQ 1 1).mulVec v = 0 ↔
      basis52.equivFun.symm v ∈ Submodule.span ℝ (Set.range laplagneP5Hom) := by
  refine ⟨fun hv ↦ ?_, fun hmem ↦ ?_⟩
  · have hq0 : v ⬝ᵥ (laplagneMatrixQ 1 1).mulVec v = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_laplagneMatrixQ_mulVec, one_mul, one_mul] at hq0
    let v10 : Fin 10 → ℝ := fun i ↦ v ⟨i.1, by omega⟩
    have hA_nonneg : 0 ≤ v10 ⬝ᵥ laplagneMatrixA.mulVec v10 := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp laplagneMatrixA_posSemidef).2 v10
      simpa only [star_trivial] using h
    have hA0 : v10 ⬝ᵥ laplagneMatrixA.mulVec v10 = 0 := by nlinarith [sq_nonneg (v 14)]
    have hv14 : v 14 = 0 := by nlinarith [sq_nonneg (v 14)]
    have hAv0 : laplagneMatrixA.mulVec v10 = 0 := by
      ext i
      have hpos : ∀ w : Fin 10 → ℝ, 0 ≤ w ⬝ᵥ laplagneMatrixA.mulVec w := fun w ↦ by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp laplagneMatrixA_posSemidef).2 w
        simpa only [star_trivial] using h
      by_contra hne
      set δ : ℝ := (laplagneMatrixA.mulVec v10) i
      set t : ℝ := -δ / (laplagneMatrixA i i)
      have hAii : laplagneMatrixA i i = 6 := by fin_cases i <;> rfl
      have hstep := hpos (v10 + Pi.single i t)
      have hquad : (v10 + Pi.single i t) ⬝ᵥ laplagneMatrixA.mulVec (v10 + Pi.single i t) =
          v10 ⬝ᵥ laplagneMatrixA.mulVec v10 + 2 * t * δ + t ^ 2 * laplagneMatrixA i i := by
        have hcross : v10 ⬝ᵥ laplagneMatrixA.mulVec (Pi.single i t) =
            t * (laplagneMatrixA.mulVec v10) i := by
          simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [laplagneMatrixA_isSymm.apply i j]
          ring
        have hleft : Pi.single i t ⬝ᵥ laplagneMatrixA.mulVec v10 =
            t * (laplagneMatrixA.mulVec v10) i := by
          simp [dotProduct, Pi.single_apply]
        have hdiag : Pi.single i t ⬝ᵥ laplagneMatrixA.mulVec (Pi.single i t) =
            t ^ 2 * laplagneMatrixA i i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          ring
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hcross, hleft, hdiag]
        dsimp [δ]
        ring
      rw [hquad, hA0, hAii] at hstep
      have hneg : 0 + 2 * (-δ / 6) * δ + (-δ / 6) ^ 2 * 6 = -δ ^ 2 / 6 := by ring
      have hδsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hne
      dsimp [t] at hstep
      rw [hAii] at hstep
      nlinarith
    have hspan4 := (laplagneMatrixA_mulVec_eq_zero_iff v10).mp hAv0
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan4
    obtain ⟨c, hc⟩ := hspan4
    rw [Finsupp.sum_fintype c (fun i a ↦ a • laplagneP4Hom i) (fun _ ↦ zero_smul ℝ _)] at hc
    have heq : basis52.equivFun.symm v =
        c 0 • laplagneP5Hom 0 + c 1 • laplagneP5Hom 1 +
        c 2 • laplagneP5Hom 2 + c 3 • laplagneP5Hom 3 +
        v 10 • laplagneP5Hom 4 + v 11 • laplagneP5Hom 5 +
        v 12 • laplagneP5Hom 6 + v 13 • laplagneP5Hom 7 := by
      apply basis52.repr.injective
      ext k
      have hk10 : ∀ j : Fin 10,
          (basis42.repr (∑ i : Fin 4, c i • laplagneP4Hom i)) j = v10 j := fun j ↦ by
        rw [hc]
        exact congrFun (basis42.equivFun.apply_symm_apply v10) j
      simp only [Fin.sum_univ_four] at hk10
      obtain ⟨hp0, hp1, hp2, hp3⟩ := laplagneP4Hom_eq_basis42
      rw [hp0, hp1, hp2, hp3] at hk10
      obtain ⟨hq0', hq1', hq2', hq3', hq4', hq5', hq6', hq7'⟩ := laplagneP5Hom_eq_basis52
      rw [hq0', hq1', hq2', hq3', hq4', hq5', hq6', hq7']
      rw [Module.Basis.equivFun_symm_apply]
      simp only [map_add, map_sub, map_neg, map_smul, Module.Basis.repr_self,
        Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, sum_univ_fifteen] at hk10 ⊢
      have h0 := hk10 0; have h1 := hk10 1; have h2 := hk10 2; have h3 := hk10 3
      have h4 := hk10 4; have h5 := hk10 5; have h6 := hk10 6; have h7 := hk10 7
      have h8 := hk10 8; have h9 := hk10 9
      dsimp [v10] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      fin_cases k <;> simp [Fin.reduceEq] <;> linarith
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hv_eq : v = ∑ i : Fin 8, c i • basis52.equivFun (laplagneP5Hom i) := by
      have hsum : ∑ i : Fin 8, c i • laplagneP5Hom i = basis52.equivFun.symm v := by
        rw [← hc]
        exact (Finsupp.sum_fintype c (fun i a ↦ a • laplagneP5Hom i) (fun _ ↦ zero_smul ℝ _)).symm
      calc v = basis52.equivFun (basis52.equivFun.symm v) :=
            (basis52.equivFun.apply_symm_apply v).symm
        _ = basis52.equivFun (∑ i : Fin 8, c i • laplagneP5Hom i) := by rw [hsum]
        _ = ∑ i : Fin 8, c i • basis52.equivFun (laplagneP5Hom i) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    rw [hv_eq, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.mulVec_smul, laplagneMatrixQ_mulVec_laplagneP5Hom 1 1 i, smul_zero]

/-- Monomial weight function on `(Fin 5) →₀ ℕ` defining the 2-parameter family of dual linear
functionals $\ell(t_1, t_2) \in H_{5,4}^*$. -/
noncomputable def laplagneDualWeight5 (t₁ t₂ : ℝ) (α : (Fin 5) →₀ ℕ) : ℝ :=
  if α 4 = 0 then
    t₁ * laplagneDualWeight4 (Finsupp.equivFunOnFinite.symm fun k : Fin 4 ↦ α k.castSucc)
  else if α 4 = 4 then t₂
  else 0

/-- The 2-parameter family of linear functionals `laplagneDualForm5 t₁ t₂` on
`homogeneousSubmodule (Fin 5) ℝ 4`. -/
noncomputable def laplagneDualForm5 (t₁ t₂ : ℝ) :
    Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4) :=
  ∑ s : {s : (Fin 5) →₀ ℕ // s.degree = 4},
    laplagneDualWeight5 t₁ t₂ s.1 • (TauCeti.homogeneousCoeffCLM 4 s.1).toLinearMap

/-- Evaluation formula for `laplagneDualForm5 t₁ t₂`. -/
theorem laplagneDualForm5_apply (t₁ t₂ : ℝ) (f : homogeneousSubmodule (Fin 5) ℝ 4) :
    laplagneDualForm5 t₁ t₂ f =
      ∑ s : {s : (Fin 5) →₀ ℕ // s.degree = 4},
        laplagneDualWeight5 t₁ t₂ s.1 * (f : MvPolynomial (Fin 5) ℝ).coeff s.1 := by
  simp [laplagneDualForm5]

/-- Evaluating `laplagneDualForm5 t₁ t₂` on a monomial $x^\alpha$ ($\deg \alpha = 4$) gives
`laplagneDualWeight5 t₁ t₂ α`. -/
theorem laplagneDualForm5_monomial (t₁ t₂ : ℝ) {α : (Fin 5) →₀ ℕ} (hα : α.degree = 4) :
    laplagneDualForm5 t₁ t₂
      ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ =
      laplagneDualWeight5 t₁ t₂ α := by
  rw [laplagneDualForm5_apply]
  have heq : (⟨α, hα⟩ : {s : (Fin 5) →₀ ℕ // s.degree = 4}) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨α, hα⟩]
  · simp [coeff_monomial]
  · intro s _ hne
    have hsne : α ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
    simp [coeff_monomial, hsne]
  · intro h; exact absurd heq h

private def monom52Coord (i : Fin 15) (k : Fin 5) : ℕ :=
  match i, k with
  | 0, 0 => 2 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 3 => 1 | 4, 1 => 2 | 5, 1 => 1 | 5, 2 => 1
  | 6, 1 => 1 | 6, 3 => 1 | 7, 2 => 2 | 8, 2 => 1 | 8, 3 => 1
  | 9, 3 => 2 | 10, 0 => 1 | 10, 4 => 1 | 11, 1 => 1 | 11, 4 => 1
  | 12, 2 => 1 | 12, 4 => 1 | 13, 3 => 1 | 13, 4 => 1 | 14, 4 => 2
  | _, _ => 0

private lemma monom52Exp_apply (i : Fin 15) (k : Fin 5) :
    monom52Exp i k = monom52Coord i k := by
  fin_cases i <;> fin_cases k <;> simp [monom52Exp, monom52Coord]

private def laplagneDualWeight5Int (t₁ t₂ : ℤ) (i j : Fin 15) : ℤ :=
  if monom52Coord i 4 + monom52Coord j 4 = 0 then
    let p := (monom52Coord i 0 + monom52Coord j 0) % 2 +
             (monom52Coord i 1 + monom52Coord j 1) % 2 +
             (monom52Coord i 2 + monom52Coord j 2) % 2 +
             (monom52Coord i 3 + monom52Coord j 3) % 2
    t₁ * (if p = 0 then 6
          else if p = 4 then 1
          else if (monom52Coord i 3 + monom52Coord j 3) % 2 = 1 then 1
          else -1)
  else if monom52Coord i 4 + monom52Coord j 4 = 4 then t₂
  else 0

private lemma laplagneDualWeight5_coord (t₁ t₂ : ℝ) (i j : Fin 15) :
    (if monom52Coord i 4 + monom52Coord j 4 = 0 then
      t₁ * (if (monom52Coord i 0 + monom52Coord j 0) % 2 +
              (monom52Coord i 1 + monom52Coord j 1) % 2 +
              (monom52Coord i 2 + monom52Coord j 2) % 2 +
              (monom52Coord i 3 + monom52Coord j 3) % 2 = 0 then 6
            else if (monom52Coord i 0 + monom52Coord j 0) % 2 +
              (monom52Coord i 1 + monom52Coord j 1) % 2 +
              (monom52Coord i 2 + monom52Coord j 2) % 2 +
              (monom52Coord i 3 + monom52Coord j 3) % 2 = 4 then 1
            else if (monom52Coord i 3 + monom52Coord j 3) % 2 = 1 then 1
            else -1)
    else if monom52Coord i 4 + monom52Coord j 4 = 4 then t₂
    else 0) = laplagneMatrixQ t₁ t₂ i j := by
  have hdec1 : ∀ a b : Fin 15, laplagneDualWeight5Int 1 0 a b = laplagneMatrixQInt 1 0 a b := by
    decide
  have hdec2 : ∀ a b : Fin 15, laplagneDualWeight5Int 0 1 a b = laplagneMatrixQInt 0 1 a b := by
    decide
  rw [laplagneMatrixQ_eq_linComb]
  have hcast1 : (laplagneDualWeight5Int 1 0 i j : ℝ) = (laplagneMatrixQInt 1 0 i j : ℝ) :=
    congrArg Int.cast (hdec1 i j)
  have hcast2 : (laplagneDualWeight5Int 0 1 i j : ℝ) = (laplagneMatrixQInt 0 1 i j : ℝ) :=
    congrArg Int.cast (hdec2 i j)
  rw [← hcast1, ← hcast2]
  simp only [laplagneDualWeight5Int]
  split_ifs <;> norm_num

/-- The Gram matrix of `sosDualBilinForm (laplagneDualForm5 t₁ t₂)` in `basis52` is
`laplagneMatrixQ t₁ t₂`. -/
theorem toMatrix_sosDualBilinForm_laplagneDualForm5 (t₁ t₂ : ℝ) :
    LinearMap.BilinForm.toMatrix basis52 (sosDualBilinForm (laplagneDualForm5 t₁ t₂)) =
      laplagneMatrixQ t₁ t₂ := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, sosDualBilinForm_apply]
  have hdeg4 : (monom52Exp i + monom52Exp j).degree = 4 := by
    rw [map_add, monom52Exp_degree, monom52Exp_degree]
  have hmul :
      (⟨(basis52 i : MvPolynomial (Fin 5) ℝ) * (basis52 j : MvPolynomial (Fin 5) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (basis52 i) (basis52 j)⟩ :
        homogeneousSubmodule (Fin 5) ℝ 4) =
      ⟨monomial (monom52Exp i + monom52Exp j) 1,
        (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hdeg4)⟩ := by
    apply Subtype.ext
    simp [coe_basis52_apply]
  rw [hmul, laplagneDualForm5_monomial t₁ t₂ hdeg4]
  simp only [laplagneDualWeight5, laplagneDualWeight4_def, Finsupp.add_apply, monom52Exp_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  exact laplagneDualWeight5_coord t₁ t₂ i j

/-- For `0 ≤ t₁` and `0 ≤ t₂`, `laplagneDualForm5 t₁ t₂` belongs to `dualSOSCone (Fin 5) 2`. -/
theorem laplagneDualForm5_mem_dualSOSCone {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    laplagneDualForm5 t₁ t₂ ∈ dualSOSCone (Fin 5) 2 :=
  (mem_dualSOSCone_iff_posSemidef_toMatrix basis52).mpr
    (toMatrix_sosDualBilinForm_laplagneDualForm5 t₁ t₂ ▸ laplagneMatrixQ_posSemidef ht₁ ht₂)

/-- `laplagneDualForm5 t₁ t₂` annihilates `laplagneG5Hom` for all `t₁, t₂ : ℝ`. -/
theorem laplagneDualForm5_apply_laplagneG5 (t₁ t₂ : ℝ) :
    laplagneDualForm5 t₁ t₂ laplagneG5Hom = 0 := by
  have hg_eq : laplagneG5Hom =
      ∑ i : Fin 8, ⟨(laplagneP5Hom i : MvPolynomial (Fin 5) ℝ) *
        (laplagneP5Hom i : MvPolynomial (Fin 5) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (laplagneP5Hom i) (laplagneP5Hom i)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change laplagneG5 = ∑ i : Fin 8, laplagneP5 i * laplagneP5 i
    rw [laplagneG5_def]
    exact Finset.sum_congr rfl fun i _ ↦ sq (laplagneP5 i)
  rw [hg_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← sosDualBilinForm_apply (laplagneDualForm5 t₁ t₂) (laplagneP5Hom i) (laplagneP5Hom i),
    LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basis52,
    toMatrix_sosDualBilinForm_laplagneDualForm5, ← Module.Basis.equivFun_apply,
    laplagneMatrixQ_mulVec_laplagneP5Hom t₁ t₂ i, dotProduct_zero]

/-- `laplagneG5Hom` lies in the topological boundary (`frontier`) of
`homogeneousSOSCone (Fin 5) 2`. -/
theorem laplagneG5Hom_mem_frontier_homogeneousSOSCone :
    laplagneG5Hom ∈
      frontier (homogeneousSOSCone (Fin 5) 2 : Set (homogeneousSubmodule (Fin 5) ℝ 4)) := by
  refine mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone
    laplagneG5Hom_mem_homogeneousSOSCone
    (laplagneDualForm5_mem_dualSOSCone zero_le_one zero_le_one)
    ?_
    (laplagneDualForm5_apply_laplagneG5 1 1)
  intro h0
  have h1 := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℝ ↦ M 14 14)
    (toMatrix_sosDualBilinForm_laplagneDualForm5 1 1)
  rw [h0] at h1
  simp [laplagneMatrixQ] at h1

/-- Every polynomial `q i` in any SOS decomposition `laplagneG5 = ∑ i : Fin k, q i ^ 2` belongs to
the real span $\langle p_1, \dots, p_8 \rangle_{\mathbb{R}}$. -/
theorem mem_span_laplagneP5_of_sum_sq_eq {k : ℕ} {q : Fin k → MvPolynomial (Fin 5) ℝ}
    (hsum : laplagneG5 = ∑ i, q i ^ 2) (i : Fin k) :
    q i ∈ Submodule.span ℝ (Set.range laplagneP5) := by
  have hker : (laplagneMatrixQ 1 1).mulVec
      (basis52.equivFun ⟨q i, (mem_homogeneousSubmodule 2 _).mpr
        (isHomogeneous_of_fin_sum_sq_eq isHomogeneous_laplagneG5 hsum i)⟩) = 0 := by
    rw [← toMatrix_sosDualBilinForm_laplagneDualForm5 1 1]
    exact toMatrix_sosDualBilinForm_mulVec_eq_zero_of_fin_sum_sq_eq basis52
      (laplagneDualForm5_mem_dualSOSCone zero_le_one zero_le_one)
      (laplagneDualForm5_apply_laplagneG5 1 1) hsum i
  have hmemHom := (laplagneMatrixQ_one_one_mulVec_eq_zero_iff _).mp hker
  rw [basis52.equivFun.symm_apply_apply, Finsupp.mem_span_range_iff_exists_finsupp] at hmemHom
  obtain ⟨c, hc⟩ := hmemHom
  have hval : q i = ∑ j : Fin 8, c j • laplagneP5 j := by
    have h1 := congrArg Subtype.val hc
    rw [Finsupp.sum_fintype c (fun j a ↦ a • laplagneP5Hom j) (fun _ ↦ zero_smul ℝ _),
      Submodule.coe_sum] at h1
    exact h1.symm
  rw [hval]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end DualMatrix5

end Papers.arxiv_2306_05959
