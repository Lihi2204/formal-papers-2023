module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10675.Preliminaries
import PaperLib.Optimization.SumOfSquares.MarkovLukacs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Nonnegativity, the Geometric Bernstein Set $\mathcal{GB}$, and Maximality
Formalizes the cubic theory of Harris and Parrilo, *Improved Nonnegativity Testing in the Bernstein
Basis via Geometric Means* (`arXiv:2309.10675v1`), under standard Lean axioms.
## Main declarations
`cubicP`, `cubicNB`, `mem_cubicNB_iff_four`, `mem_cubicP_iff_exists_linear_sq`, `cubicGramM1`,
`cubicGramM2`, `eval_eq_cubicGramM1_add_cubicGramM2`, `posSemidef_cubicGramM1_iff_mem_rotatedSOC`,
`posSemidef_cubicGramM2_iff_mem_rotatedSOC`, `cubic_rotatedSOC_iff_ineqs`,
`mem_cubicP_iff_exists_rotatedSOC`, `mem_cubicP_iff_exists_posSemidef_gram`,
`setOf_cubic_rotatedSOC_subset_cubicP`, `convex_setOf_cubic_rotatedSOC`,
`mem_cubicNB_iff_rotatedSOC_zero`, `cubicExamplePoly`, `bernsteinCoeff_cubicExamplePoly`,
`cubicC1`, `cubicC2`, `cubicGB`, `cubicC1_cubicC2_mem_rotatedSOC`, `cubicNB_subset_cubicGB`,
`cubicGB_subset_cubicP`, `cubicNB_ssubset_cubicGB`, `cubicGB_ssubset_cubicP`, `not_convex_cubicGB`,
`mem_cubicGB_diff_cubicNB_cases`, `cubicStarFn`, `cubicParamSet`, `cubicParamSet_zero`,
`cubicParamSet_cubicStarFn`, `comp_one_sub_X_mem_cubicParamSet_iff`, `cubicParamSetEq13`,
`cubicParamSetEq13_cubicStarFn`, `exists_not_flip_invariant_cubicParamSetEq13`,
`eq_cubicStarFn_or_eq_of_cubicParamSet_subset`, `cubicParamSet_not_subset_of_ne`,
`eq_cubicStarFn_or_eq_of_cubicParamSetEq13_subset`, `cubicParamSetEq13_not_subset_of_ne`.
## Source correspondence
- `sections/intro.tex` (L14–34): `mem_cubicP_iff_exists_linear_sq`, Defs. 1–2 (`cubicP`, `cubicNB`),
  eq. (2) (`cubicGB`).
- `sections/simple_condition.tex` (L6–75): Lemma 2 (`\label{lem:nonnegative_socp}`,
  `mem_cubicP_iff_exists_rotatedSOC`), eq. (11) & Remark 1 (`cubicGramM1`, `cubicGramM2`,
  `eval_eq_cubicGramM1_add_cubicGramM2`, `mem_cubicP_iff_exists_posSemidef_gram`), constant choices
  (`setOf_cubic_rotatedSOC_subset_cubicP`, `convex_setOf_cubic_rotatedSOC`,
  `mem_cubicNB_iff_rotatedSOC_zero`, `cubicExamplePoly`, `bernsteinCoeff_cubicExamplePoly`),
  `\label{eqn:cubic_c1c2}` (`cubicC1`, `cubicC2`), Def. 5 (`\label{eqn:definingGB}`, `cubicGB`),
  Figure 2 (`cubicNB_ssubset_cubicGB`, `cubicGB_ssubset_cubicP`, `not_convex_cubicGB`).
- `sections/choices_made.tex` & `appendix/P2proofs.tex`: Theorem 1
  (`\label{thm:1in2in3}`, `cubicNB_subset_cubicGB`, `cubicGB_subset_cubicP`), $S(f)$ & $f^*$
  (`cubicStarFn`, `cubicParamSet`, `comp_one_sub_X_mem_cubicParamSet_iff`, `cubicParamSetEq13`,
  `exists_not_flip_invariant_cubicParamSetEq13`), Proposition 1 (`\label{prop:tight}`,
  `cubicParamSet_not_subset_of_ne`, `eq_cubicStarFn_or_eq_of_cubicParamSet_subset`,
  `cubicParamSetEq13_not_subset_of_ne`, `eq_cubicStarFn_or_eq_of_cubicParamSetEq13_subset`).
-/
namespace Papers.arxiv_2309_10675
public section
noncomputable section
open Polynomial
open scoped Matrix
/-! ### 1. Cubic Cones $\mathcal{P}$ and $\mathcal{NB}$ -/

/-- The cone $\mathcal{P}$ of cubic polynomials ($\deg p \le 3$) nonnegative on $[0, 1]$. -/
def cubicP : Set ℝ[X] := nonnegPolyOnUnitInterval 3
/-- Definitional unfolding of `cubicP`. -/
lemma cubicP_def : cubicP = nonnegPolyOnUnitInterval 3 := by rfl
/-- Membership characterization for `cubicP`. -/
@[simp, grind =] theorem mem_cubicP_iff {p : ℝ[X]} :
    p ∈ cubicP ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := by
  rw [cubicP_def, mem_nonnegPolyOnUnitInterval_iff]; rfl
/-- Cone $\mathcal{NB}$ of cubic polynomials with nonnegative degree-3 Bernstein coefficients. -/
def cubicNB : Set ℝ[X] :=
  {p | p ∈ Polynomial.degreeLE ℝ 3 ∧ ∀ i : Fin 4, 0 ≤ bernsteinCoeff 3 p i.1}
/-- Definitional unfolding of `cubicNB`. -/
lemma cubicNB_def :
    cubicNB = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧ ∀ i : Fin 4, 0 ≤ bernsteinCoeff 3 p i.1} := by rfl
/-- Membership characterization for `cubicNB`. -/
@[simp, grind =] theorem mem_cubicNB_iff {p : ℝ[X]} :
    p ∈ cubicNB ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ ∀ i : Fin 4, 0 ≤ bernsteinCoeff 3 p i.1 := by rfl
/-- Explicit four-coefficient characterization of membership in `cubicNB`. -/
theorem mem_cubicNB_iff_four {p : ℝ[X]} :
    p ∈ cubicNB ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 ≤ bernsteinCoeff 3 p 0 ∧
      0 ≤ bernsteinCoeff 3 p 1 ∧ 0 ≤ bernsteinCoeff 3 p 2 ∧ 0 ≤ bernsteinCoeff 3 p 3 := by
  rw [mem_cubicNB_iff]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, h 0, h 1, h 2, h 3⟩,
    fun ⟨hp, h0, h1, h2, h3⟩ ↦ ⟨hp, fun i ↦ by fin_cases i <;> assumption⟩⟩
private def cubicOfBernstein (b₀ b₁ b₂ b₃ : ℝ) : ℝ[X] :=
  ∑ i : Fin 4, (![b₀, b₁, b₂, b₃] : Fin 4 → ℝ) i • bernsteinPolynomial ℝ 3 i.1
private lemma cubicOfBernstein_mem_degreeLE (b₀ b₁ b₂ b₃ : ℝ) :
    cubicOfBernstein b₀ b₁ b₂ b₃ ∈ Polynomial.degreeLE ℝ 3 :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE 3 i.1)
@[simp] private lemma bernsteinCoeff_cubicOfBernstein_zero (b₀ b₁ b₂ b₃ : ℝ) :
    bernsteinCoeff 3 (cubicOfBernstein b₀ b₁ b₂ b₃) 0 = b₀ :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![b₀, b₁, b₂, b₃] 0
@[simp] private lemma bernsteinCoeff_cubicOfBernstein_one (b₀ b₁ b₂ b₃ : ℝ) :
    bernsteinCoeff 3 (cubicOfBernstein b₀ b₁ b₂ b₃) 1 = b₁ :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![b₀, b₁, b₂, b₃] 1
@[simp] private lemma bernsteinCoeff_cubicOfBernstein_two (b₀ b₁ b₂ b₃ : ℝ) :
    bernsteinCoeff 3 (cubicOfBernstein b₀ b₁ b₂ b₃) 2 = b₂ :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![b₀, b₁, b₂, b₃] 2
@[simp] private lemma bernsteinCoeff_cubicOfBernstein_three (b₀ b₁ b₂ b₃ : ℝ) :
    bernsteinCoeff 3 (cubicOfBernstein b₀ b₁ b₂ b₃) 3 = b₃ :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![b₀, b₁, b₂, b₃] 3
private lemma eval_cubicOfBernstein (b₀ b₁ b₂ b₃ x : ℝ) :
    (cubicOfBernstein b₀ b₁ b₂ b₃).eval x = b₀ * (1 - x) ^ 3 + b₁ * (3 * x * (1 - x) ^ 2) +
      b₂ * (3 * x ^ 2 * (1 - x)) + b₃ * x ^ 3 := by
  simp [cubicOfBernstein, Fin.sum_univ_four, bernsteinPolynomial_three_zero,
    bernsteinPolynomial_three_one, bernsteinPolynomial_three_two, bernsteinPolynomial_three_three]
private lemma le_of_sq_le_sq_of_nonpos {t c : ℝ} (hsq : c ^ 2 ≤ t ^ 2) (ht : t ≤ 0) : t ≤ c := by
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonpos ht] at h; linarith [neg_le_abs c]

/-! ### 2. Rotated Second-Order Cone, $2 \times 2$ Gram Matrices, and Markov–Lukács -/

/-- First $2 \times 2$ Gram matrix weighted by $1 - x$. -/
def cubicGramM1 (p : ℝ[X]) (c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![bernsteinCoeff 3 p 0, c₁ / 2], ![c₁ / 2, 3 * bernsteinCoeff 3 p 2 - c₂]]
/-- Definitional unfolding of `cubicGramM1`. -/
lemma cubicGramM1_def (p : ℝ[X]) (c₁ c₂ : ℝ) : cubicGramM1 p c₁ c₂ =
    Matrix.of ![![bernsteinCoeff 3 p 0, c₁ / 2], ![c₁ / 2, 3 * bernsteinCoeff 3 p 2 - c₂]] := by rfl
/-- Second $2 \times 2$ Gram matrix weighted by $x$. -/
def cubicGramM2 (p : ℝ[X]) (c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 * bernsteinCoeff 3 p 1 - c₁, c₂ / 2], ![c₂ / 2, bernsteinCoeff 3 p 3]]
/-- Definitional unfolding of `cubicGramM2`. -/
lemma cubicGramM2_def (p : ℝ[X]) (c₁ c₂ : ℝ) : cubicGramM2 p c₁ c₂ =
    Matrix.of ![![3 * bernsteinCoeff 3 p 1 - c₁, c₂ / 2], ![c₂ / 2, bernsteinCoeff 3 p 3]] := by rfl
/-- Identity $p(x) = (1 - x)\,v(x)^\top M_1 v(x) + x\,v(x)^\top M_2 v(x)$. -/
theorem eval_eq_cubicGramM1_add_cubicGramM2 {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3)
    (c₁ c₂ x : ℝ) : p.eval x = (1 - x) * (![1 - x, x] ⬝ᵥ (cubicGramM1 p c₁ c₂ *ᵥ ![1 - x, x])) +
      x * (![1 - x, x] ⬝ᵥ (cubicGramM2 p c₁ c₂ *ᵥ ![1 - x, x])) := by
  conv_lhs => rw [cubic_eq_sum_bernsteinCoeff hp]
  simp [cubicGramM1_def, cubicGramM2_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
/-- Positive semidefiniteness of `cubicGramM1` as rotated second-order cone membership. -/
theorem posSemidef_cubicGramM1_iff_mem_rotatedSOC (p : ℝ[X]) (c₁ c₂ : ℝ) :
    (cubicGramM1 p c₁ c₂).PosSemidef ↔
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC := by
  rw [cubicGramM1_def, show c₁ / 2 = c₁ / Real.sqrt 2 / Real.sqrt 2 by
      rw [div_div, Real.mul_self_sqrt (by norm_num)], ← mem_rotatedSOC_iff_posSemidef_matrix,
    mem_rotatedSOC_iff, mem_rotatedSOC_iff, div_pow, div_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  exact ⟨fun ⟨h0, _, _⟩ ↦ ⟨h0, by linarith, by linarith⟩,
    fun ⟨h0, _, _⟩ ↦ ⟨h0, by linarith, by linarith⟩⟩
/-- Positive semidefiniteness of `cubicGramM2` as rotated second-order cone membership. -/
theorem posSemidef_cubicGramM2_iff_mem_rotatedSOC (p : ℝ[X]) (c₁ c₂ : ℝ) :
    (cubicGramM2 p c₁ c₂).PosSemidef ↔
      (bernsteinCoeff 3 p 1 - c₁ / 3, bernsteinCoeff 3 p 3, c₂ / Real.sqrt 6) ∈ rotatedSOC := by
  rw [cubicGramM2_def, show c₂ / 2 = c₂ / Real.sqrt 2 / Real.sqrt 2 by
      rw [div_div, Real.mul_self_sqrt (by norm_num)], ← mem_rotatedSOC_iff_posSemidef_matrix,
    mem_rotatedSOC_iff, mem_rotatedSOC_iff, div_pow, div_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  exact ⟨fun ⟨_, h1, _⟩ ↦ ⟨by linarith, h1, by linarith⟩,
    fun ⟨_, h1, _⟩ ↦ ⟨by linarith, h1, by linarith⟩⟩
/-- Scalar inequality expansion of the two rotated second-order cone conditions for a cubic $p$. -/
theorem cubic_rotatedSOC_iff_ineqs {p : ℝ[X]} {c₁ c₂ : ℝ} :
    ((bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - c₁ / 3, bernsteinCoeff 3 p 3, c₂ / Real.sqrt 6) ∈ rotatedSOC) ↔
      0 ≤ bernsteinCoeff 3 p 0 ∧ 0 ≤ bernsteinCoeff 3 p 3 ∧ 0 ≤ 3 * bernsteinCoeff 3 p 2 - c₂ ∧
        c₁ ^ 2 ≤ 4 * bernsteinCoeff 3 p 0 * (3 * bernsteinCoeff 3 p 2 - c₂) ∧
        0 ≤ 3 * bernsteinCoeff 3 p 1 - c₁ ∧
        c₂ ^ 2 ≤ 4 * bernsteinCoeff 3 p 3 * (3 * bernsteinCoeff 3 p 1 - c₁) := by
  rw [mem_rotatedSOC_iff, mem_rotatedSOC_iff]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  exact ⟨fun ⟨⟨hp0, _, _⟩, ⟨_, hp3, _⟩⟩ ↦ ⟨hp0, hp3, by linarith, by linarith, by linarith,
      by linarith⟩,
    fun ⟨hp0, hp3, _, _, _, _⟩ ↦ ⟨⟨hp0, by linarith, by linarith⟩, ⟨by linarith, hp3, by linarith⟩⟩⟩
private lemma eval_linear_bernstein {q : ℝ[X]} (hq : q.natDegree ≤ 1) (x : ℝ) :
    q.eval x = q.eval 0 * (1 - x) + q.eval 1 * x := by
  have h (t : ℝ) : q.eval t = q.coeff 1 * t + q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq]; simp
  rw [h x, h 0, h 1]; ring
/-- Rotated second-order cone characterization of cubic nonnegativity on $[0, 1]$. -/
theorem mem_cubicP_iff_exists_rotatedSOC {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    p ∈ cubicP ↔ ∃ c₁ c₂ : ℝ,
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC ∧
        (bernsteinCoeff 3 p 1 - c₁ / 3, bernsteinCoeff 3 p 3, c₂ / Real.sqrt 6) ∈ rotatedSOC := by
  rw [mem_cubicP_iff]; constructor
  · rintro ⟨_, hnn⟩
    obtain ⟨u₀, v₀, u₁, v₁, hu₀, hv₀, hu₁, hv₁, hp_eq⟩ :=
      (Optimization.SumOfSquares.exists_odd_four_sq_interval_iff (by norm_num : (0 : ℝ) < 1)
        (k := 1) (p := p)).mp ⟨(mem_degreeLE_iff_natDegree_le 3 p).mp hp, hnn⟩
    let a₀ := u₁.eval 0; let a₁ := u₁.eval 1; let b₀ := v₁.eval 0; let b₁ := v₁.eval 1
    let d₀ := u₀.eval 0; let d₁ := u₀.eval 1; let e₀ := v₀.eval 0; let e₁ := v₀.eval 1
    have hp_bern : p = cubicOfBernstein (a₀ ^ 2 + b₀ ^ 2)
        ((2 * (a₀ * a₁ + b₀ * b₁) + (d₀ ^ 2 + e₀ ^ 2)) / 3)
        (((a₁ ^ 2 + b₁ ^ 2) + 2 * (d₀ * d₁ + e₀ * e₁)) / 3) (d₁ ^ 2 + e₁ ^ 2) := by
      apply Polynomial.funext; intro x; rw [hp_eq, eval_cubicOfBernstein]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, eval_linear_bernstein hu₀ x,
        eval_linear_bernstein hv₀ x, eval_linear_bernstein hu₁ x, eval_linear_bernstein hv₁ x,
        a₀, a₁, b₀, b₁, d₀, d₁, e₀, e₁]; ring
    refine ⟨2 * (a₀ * a₁ + b₀ * b₁), 2 * (d₀ * d₁ + e₀ * e₁), ?_⟩
    rw [cubic_rotatedSOC_iff_ineqs, hp_bern, bernsteinCoeff_cubicOfBernstein_zero,
      bernsteinCoeff_cubicOfBernstein_one, bernsteinCoeff_cubicOfBernstein_two,
      bernsteinCoeff_cubicOfBernstein_three]
    exact ⟨by positivity, by positivity, by linarith [sq_nonneg a₁, sq_nonneg b₁],
      by nlinarith [sq_nonneg (a₀ * b₁ - a₁ * b₀)], by linarith [sq_nonneg d₀, sq_nonneg e₀],
      by nlinarith [sq_nonneg (d₀ * e₁ - d₁ * e₀)]⟩
  · rintro ⟨c₁, c₂, h1, h2⟩; refine ⟨hp, fun x hx ↦ ?_⟩
    have hb1 := bernsteinPolynomial_mem_rotatedSOC (d := 3) (i := 1) (by omega) (by omega) hx
    have hb2 := bernsteinPolynomial_mem_rotatedSOC (d := 3) (i := 2) (by omega) (by omega) hx
    rw [bernsteinM_three_one] at hb1; rw [bernsteinM_three_two] at hb2
    have hsd1 := self_dual_rotatedSOC h1 hb1; have hsd2 := self_dual_rotatedSOC h2 hb2
    have hprod : Real.sqrt 6 * Real.sqrt (3 / 2 : ℝ) = 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * (3 / 2) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [div_mul_div_comm, hprod] at hsd1 hsd2; rw [eval_eq_sum_bernsteinCoeff hp x]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith
/-- Positive-semidefinite $2 \times 2$ Gram-matrix characterization of $\mathcal{P}$. -/
theorem mem_cubicP_iff_exists_posSemidef_gram {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    p ∈ cubicP ↔
      ∃ c₁ c₂ : ℝ, (cubicGramM1 p c₁ c₂).PosSemidef ∧ (cubicGramM2 p c₁ c₂).PosSemidef := by
  rw [mem_cubicP_iff_exists_rotatedSOC hp]
  simp_rw [posSemidef_cubicGramM1_iff_mem_rotatedSOC, posSemidef_cubicGramM2_iff_mem_rotatedSOC]
private lemma boundary_zero_side {a b d c₁ c₂ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ 3 * d - c₂)
    (hc1 : c₁ ^ 2 ≤ 0) (hc2 : c₂ ^ 2 ≤ 4 * b * (3 * a - c₁)) (ha : 0 ≤ 3 * a - c₁) :
    ∃ t : ℝ, 0 ≤ 3 * d - t ∧ t ^ 2 = 4 * b * (3 * a) ∧ 0 ≤ 3 * a := by
  have hc1' : c₁ = 0 := by nlinarith [sq_nonneg c₁]
  rw [hc1', sub_zero] at ha hc2
  have ht : (-Real.sqrt (12 * a * b)) ^ 2 = 12 * a * b := by
    rw [neg_sq, Real.sq_sqrt (by linarith [mul_nonneg ha hb])]
  have hle := le_of_sq_le_sq_of_nonpos (by linarith : c₂ ^ 2 ≤ (-Real.sqrt (12 * a * b)) ^ 2)
    (by linarith [Real.sqrt_nonneg (12 * a * b)])
  exact ⟨-Real.sqrt (12 * a * b), by linarith, by linarith, ha⟩
private lemma exists_boundary_c1_c2 {p₀ p₁ p₂ p₃ c₁ c₂ : ℝ} (hp0 : 0 ≤ p₀) (hp3 : 0 ≤ p₃)
    (hp2 : 0 ≤ 3 * p₂ - c₂) (hq1 : c₁ ^ 2 ≤ 4 * p₀ * (3 * p₂ - c₂))
    (hp1 : 0 ≤ 3 * p₁ - c₁) (hq2 : c₂ ^ 2 ≤ 4 * p₃ * (3 * p₁ - c₁)) :
    ∃ c₁' c₂' : ℝ, 0 ≤ 3 * p₂ - c₂' ∧ c₁' ^ 2 = 4 * p₀ * (3 * p₂ - c₂') ∧
      0 ≤ 3 * p₁ - c₁' ∧ c₂' ^ 2 = 4 * p₃ * (3 * p₁ - c₁') := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0_pos
  · obtain ⟨t, ht1, ht2, ht3⟩ := boundary_zero_side hp3 hp2 (by linarith) hq2 hp1
    exact ⟨0, t, ht1, by ring, by linarith, by linarith⟩
  · rcases eq_or_lt_of_le hp3 with rfl | hp3_pos
    · obtain ⟨t, ht1, ht2, ht3⟩ := boundary_zero_side hp0_pos.le hp1 (by linarith) hq1 hp2
      exact ⟨t, 0, by linarith, by linarith, ht1, by ring⟩
    · let tL := -Real.sqrt (4 * p₃ * (3 * p₁ - c₁))
      let g : ℝ → ℝ := fun t ↦ t + (3 * p₁ - t ^ 2 / (4 * p₃)) ^ 2 / (4 * p₀) - 3 * p₂
      have htL_sq : tL ^ 2 = 4 * p₃ * (3 * p₁ - c₁) := by
        dsimp [tL]; rw [neg_sq, Real.sq_sqrt (mul_nonneg (by positivity) hp1)]
      have htL_le := le_of_sq_le_sq_of_nonpos (hq2.trans_eq htL_sq.symm)
        (by dsimp [tL]; linarith [Real.sqrt_nonneg (4 * p₃ * (3 * p₁ - c₁))])
      have hgL : g tL ≤ 0 := by
        dsimp [g]; rw [show 3 * p₁ - tL ^ 2 / (4 * p₃) = c₁ by
          rw [htL_sq, mul_div_cancel_left₀ _ (by positivity)]; ring]
        linarith [(div_le_iff₀ (show 0 < 4 * p₀ by positivity)).mpr
          (by nlinarith [hq1, htL_le, hp0_pos] : c₁ ^ 2 ≤ (3 * p₂ - tL) * (4 * p₀))]
      have hgR : 0 ≤ g (max tL (3 * p₂)) := by
        dsimp [g]; linarith [le_max_right tL (3 * p₂),
          show 0 ≤ (3 * p₁ - max tL (3 * p₂) ^ 2 / (4 * p₃)) ^ 2 / (4 * p₀) by positivity]
      obtain ⟨t, _, hgt⟩ := intermediate_value_Icc (le_max_left tL (3 * p₂))
        (by fun_prop : Continuous g).continuousOn ⟨hgL, hgR⟩
      dsimp [g] at hgt; have hnn : 0 ≤ (3 * p₁ - t ^ 2 / (4 * p₃)) ^ 2 / (4 * p₀) := by positivity
      have heq : (3 * p₁ - t ^ 2 / (4 * p₃)) ^ 2 / (4 * p₀) = 3 * p₂ - t := by linarith
      refine ⟨3 * p₁ - t ^ 2 / (4 * p₃), t, by linarith, by rw [← heq]; field_simp [hp0_pos.ne'],
        ?_, by field_simp [hp3_pos.ne']; ring⟩
      rw [show 3 * p₁ - (3 * p₁ - t ^ 2 / (4 * p₃)) = t ^ 2 / (4 * p₃) by ring]; positivity
private lemma exists_linear_factor {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsq : c ^ 2 = 4 * u * v) :
    ∃ a₀ a₁ : ℝ, a₀ ^ 2 = u ∧ a₁ ^ 2 = v ∧ 2 * a₀ * a₁ = c ∧
      Polynomial.C a₀ * (1 - X) + Polynomial.C a₁ * X ∈ Polynomial.degreeLE ℝ 1 := by
  refine ⟨Real.sqrt u, if 0 ≤ c then Real.sqrt v else -Real.sqrt v, Real.sq_sqrt hu,
    by split_ifs <;> simp [Real.sq_sqrt hv], ?_, ?_⟩
  · have habs : 2 * Real.sqrt u * Real.sqrt v = |c| := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num),
        ← Real.sqrt_mul (by positivity), show 2 ^ 2 * u * v = c ^ 2 by linarith,
        Real.sqrt_sq_eq_abs]
    split_ifs with hc
    · rw [habs, abs_of_nonneg hc]
    · rw [mul_neg, habs, abs_of_neg (lt_of_not_ge hc), neg_neg]
  · rw [show (1 - X : ℝ[X]) = bernsteinPolynomial ℝ 1 0 by simp [bernsteinPolynomial],
      show (X : ℝ[X]) = bernsteinPolynomial ℝ 1 1 by simp [bernsteinPolynomial],
      ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE 1 0))
      (Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE 1 1))
/-- Exact cubic Markov–Lukács single-square characterization on $[0, 1]$. -/
theorem mem_cubicP_iff_exists_linear_sq {p : ℝ[X]} :
    p ∈ cubicP ↔ ∃ s₁ s₂ : ℝ[X], s₁ ∈ Polynomial.degreeLE ℝ 1 ∧ s₂ ∈ Polynomial.degreeLE ℝ 1 ∧
      p = X * s₁ ^ 2 + (1 - X) * s₂ ^ 2 := by
  constructor
  · intro hpP; have hp : p ∈ Polynomial.degreeLE ℝ 3 := (mem_cubicP_iff.mp hpP).1
    obtain ⟨c₁, c₂, hsoc⟩ := (mem_cubicP_iff_exists_rotatedSOC hp).mp hpP
    obtain ⟨hp0, hp3, hp2, hq1, hp1, hq2⟩ := cubic_rotatedSOC_iff_ineqs.mp hsoc
    obtain ⟨c₁', c₂', hp2', hq1', hp1', hq2'⟩ := exists_boundary_c1_c2 hp0 hp3 hp2 hq1 hp1 hq2
    obtain ⟨a₀, a₁, ha0, ha1, hap, hs₂⟩ := exists_linear_factor hp0 hp2' hq1'
    obtain ⟨d₀, d₁, hd0, hd1, hdp, hs₁⟩ := exists_linear_factor hp1' hp3 (by linarith : c₂' ^ 2 = _)
    refine ⟨Polynomial.C d₀ * (1 - X) + Polynomial.C d₁ * X,
      Polynomial.C a₀ * (1 - X) + Polynomial.C a₁ * X, hs₁, hs₂, ?_⟩
    apply Polynomial.funext; intro x; conv_lhs => rw [cubic_eq_sum_bernsteinCoeff hp]
    rw [← ha0, ← hd1, show bernsteinCoeff 3 p 1 = (2 * a₀ * a₁ + d₀ ^ 2) / 3 by rw [hap, hd0]; ring,
      show bernsteinCoeff 3 p 2 = (a₁ ^ 2 + 2 * d₀ * d₁) / 3 by rw [ha1, hdp]; ring]
    simp; ring
  · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    obtain ⟨hdeg, hnn⟩ := (Optimization.SumOfSquares.exists_odd_four_sq_interval_iff
      (by norm_num : (0 : ℝ) < 1) (k := 1) (p := X * s₁ ^ 2 + (1 - X) * s₂ ^ 2)).mpr
      ⟨s₁, 0, s₂, 0, (mem_degreeLE_iff_natDegree_le 1 s₁).mp hs₁, by simp,
        (mem_degreeLE_iff_natDegree_le 1 s₂).mp hs₂, by simp, by simp⟩
    exact mem_cubicP_iff.mpr ⟨(mem_degreeLE_iff_natDegree_le 3 _).mpr hdeg, hnn⟩
/-! ### 3. Constant Decision Strategies, Concrete Witness, and Definition of $\mathcal{GB}$ -/
/-- Cubics feasible at fixed constants $c_1, c_2$ belong to $\mathcal{P}$. -/
theorem setOf_cubic_rotatedSOC_subset_cubicP (c₁ c₂ : ℝ) :
    {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - c₁ / 3, bernsteinCoeff 3 p 3, c₂ / Real.sqrt 6) ∈ rotatedSOC} ⊆
      cubicP := fun _ ⟨hp, h1, h2⟩ ↦ (mem_cubicP_iff_exists_rotatedSOC hp).mpr ⟨c₁, c₂, h1, h2⟩
/-- For fixed constants $c_1, c_2$, the rotated SOCP feasible set of cubics is convex. -/
theorem convex_setOf_cubic_rotatedSOC (c₁ c₂ : ℝ) :
    Convex ℝ {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - c₁ / 3, bernsteinCoeff 3 p 3, c₂ / Real.sqrt 6) ∈ rotatedSOC} := by
  rintro p ⟨hp, hp1, hp2⟩ q ⟨hq, hq1, hq2⟩ a b ha hb hab
  have hap := Submodule.smul_mem _ a hp; have hbq := Submodule.smul_mem _ b hq
  have hlin (i : ℤ) : bernsteinCoeff 3 (a • p + b • q) i =
      a * bernsteinCoeff 3 p i + b * bernsteinCoeff 3 q i := by
    rw [bernsteinCoeff_add hap hbq, bernsteinCoeff_smul a hp, bernsteinCoeff_smul b hq]
  refine ⟨Submodule.add_mem _ hap hbq, ?_, ?_⟩
  · convert convex_rotatedSOC hp1 hq1 ha hb hab using 1
    simp only [hlin, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact Prod.ext rfl (Prod.ext (by linear_combination (c₂ / 3) * hab)
      (by linear_combination -(c₁ / Real.sqrt 6) * hab))
  · convert convex_rotatedSOC hp2 hq2 ha hb hab using 1
    simp only [hlin, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact Prod.ext (by linear_combination (c₁ / 3) * hab)
      (Prod.ext rfl (by linear_combination -(c₂ / Real.sqrt 6) * hab))
/-- Fixing $(c_1, c_2) = (0, 0)$ in the rotated SOCP condition characterizes $\mathcal{NB}$. -/
theorem mem_cubicNB_iff_rotatedSOC_zero {p : ℝ[X]} :
    p ∈ cubicNB ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - 0 / 3, 0 / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - 0 / 3, bernsteinCoeff 3 p 3, 0 / Real.sqrt 6) ∈ rotatedSOC := by
  rw [mem_cubicNB_iff_four, cubic_rotatedSOC_iff_ineqs]
  exact ⟨fun ⟨hp, hp0, hp1, hp2, hp3⟩ ↦ ⟨hp, hp0, hp3, by linarith, by nlinarith, by linarith,
      by nlinarith⟩, fun ⟨hp, hp0, hp3, hp2, _, hp1, _⟩ ↦ ⟨hp, hp0, by linarith, by linarith, hp3⟩⟩
/-- Concrete nonnegative cubic $(1 - X)(1 - 4 X)^2 + X^3$ with coeffs $(1, -2, 3, 1)$. -/
def cubicExamplePoly : ℝ[X] := (1 - X) * (1 - 4 * X) ^ 2 + X ^ 3
/-- Definitional unfolding of `cubicExamplePoly`. -/
lemma cubicExamplePoly_def : cubicExamplePoly = (1 - X) * (1 - 4 * X) ^ 2 + X ^ 3 := by rfl
private lemma cubicExamplePoly_eq : cubicExamplePoly = cubicOfBernstein 1 (-2) 3 1 := by
  apply Polynomial.funext; intro x; rw [cubicExamplePoly_def, eval_cubicOfBernstein]; simp; ring
/-- Bernstein coefficients $(1, -2, 3, 1)$ and SOCP witness $(-6, 0)$ for `cubicExamplePoly`. -/
theorem bernsteinCoeff_cubicExamplePoly :
    cubicExamplePoly ∈ Polynomial.degreeLE ℝ 3 ∧
      (fun i : Fin 4 ↦ bernsteinCoeff 3 cubicExamplePoly i.1) = ![1, -2, 3, 1] ∧
      cubicExamplePoly ∉ cubicNB ∧
      ((bernsteinCoeff 3 cubicExamplePoly 0, bernsteinCoeff 3 cubicExamplePoly 2 - 0 / 3,
          (-6 : ℝ) / Real.sqrt 6) ∈ rotatedSOC ∧
        (bernsteinCoeff 3 cubicExamplePoly 1 - (-6 : ℝ) / 3,
          bernsteinCoeff 3 cubicExamplePoly 3, 0 / Real.sqrt 6) ∈ rotatedSOC) := by
  rw [cubicExamplePoly_eq]
  refine ⟨cubicOfBernstein_mem_degreeLE _ _ _ _, funext fun i ↦ by fin_cases i <;> simp, ?_, ?_⟩
  · rw [mem_cubicNB_iff_four]; norm_num
  · rw [cubic_rotatedSOC_iff_ineqs]; norm_num
/-- Explicit geometric-mean decision function $c_1(p) = -2\sqrt{3 p_0 (p_2)_+}$. -/
def cubicC1 (p : ℝ[X]) : ℝ :=
  -2 * Real.sqrt (3 * bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺)
/-- Definitional unfolding of `cubicC1`. -/
lemma cubicC1_def (p : ℝ[X]) :
    cubicC1 p = -2 * Real.sqrt (3 * bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺) := by rfl
/-- Explicit geometric-mean decision function $c_2(p) = -2\sqrt{3 p_3 (p_1)_+}$. -/
def cubicC2 (p : ℝ[X]) : ℝ :=
  -2 * Real.sqrt (3 * bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺)
/-- Definitional unfolding of `cubicC2`. -/
lemma cubicC2_def (p : ℝ[X]) :
    cubicC2 p = -2 * Real.sqrt (3 * bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺) := by rfl
/-- The geometric Bernstein set $\mathcal{GB}$ of cubics $p \in \mathbb{R}_3[x]$. -/
def cubicGB : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 ≤ bernsteinCoeff 3 p 0 ∧
  0 ≤ bernsteinCoeff 3 p 3 ∧
  -2 * Real.sqrt (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3) ≤ bernsteinCoeff 3 p 2 ∧
  -2 * Real.sqrt (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3) ≤ bernsteinCoeff 3 p 1}
/-- Definitional unfolding of `cubicGB`. -/
lemma cubicGB_def : cubicGB = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 ≤ bernsteinCoeff 3 p 0 ∧
    0 ≤ bernsteinCoeff 3 p 3 ∧
    -2 * Real.sqrt (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3) ≤
      bernsteinCoeff 3 p 2 ∧
    -2 * Real.sqrt (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3) ≤
      bernsteinCoeff 3 p 1} := by rfl
/-- Membership characterization for `cubicGB`. -/
@[simp, grind =] theorem mem_cubicGB_iff {p : ℝ[X]} :
    p ∈ cubicGB ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 ≤ bernsteinCoeff 3 p 0 ∧
      0 ≤ bernsteinCoeff 3 p 3 ∧
      -2 * Real.sqrt (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3) ≤
        bernsteinCoeff 3 p 2 ∧
      -2 * Real.sqrt (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3) ≤
        bernsteinCoeff 3 p 1 := by rfl
private lemma sqrt_three_mul_eq_three_mul_sqrt_div (a : ℝ) :
    Real.sqrt (3 * a) = 3 * Real.sqrt (a / 3) := by
  rw [show 3 * a = 3 ^ 2 * (a / 3) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma gb_quad_ineq {a b x : ℝ} (ha : 0 ≤ a) (hlin : 0 ≤ 3 * b - (-2 * Real.sqrt x)) :
    (-2 * Real.sqrt (3 * a * b⁺)) ^ 2 ≤ 4 * a * (3 * b - (-2 * Real.sqrt x)) := by
  rw [show (-2 * Real.sqrt (3 * a * b⁺)) ^ 2 = 4 * Real.sqrt (3 * a * b⁺) ^ 2 by ring,
    Real.sq_sqrt (mul_nonneg (by positivity) (posPart_nonneg b))]
  rcases le_or_gt 0 b with hb | hb
  · rw [posPart_eq_self.mpr hb]; nlinarith [Real.sqrt_nonneg x]
  · rw [posPart_eq_zero.mpr hb.le, mul_zero, mul_zero]; positivity
/-! ### 4. Inclusions $\mathcal{NB} \subset \mathcal{GB} \subset \mathcal{P}$, Strictness, and
Non-Convexity -/
/-- Every cubic with nonnegative Bernstein coefficients belongs to $\mathcal{GB}$. -/
theorem cubicNB_subset_cubicGB : cubicNB ⊆ cubicGB := fun p hp ↦ by
  obtain ⟨hdeg, hp0, _, hp2, hp3⟩ := mem_cubicNB_iff_four.mp hp
  exact mem_cubicGB_iff.mpr ⟨hdeg, hp0, hp3,
    by linarith [Real.sqrt_nonneg (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3)],
    by linarith [Real.sqrt_nonneg (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3)]⟩
/-- Membership $p \in \mathcal{GB}$ as SOCP feasibility at `cubicC1 p` and `cubicC2 p`. -/
theorem cubicC1_cubicC2_mem_rotatedSOC {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    p ∈ cubicGB ↔
      (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - cubicC2 p / 3,
          cubicC1 p / Real.sqrt 6) ∈ rotatedSOC ∧
        (bernsteinCoeff 3 p 1 - cubicC1 p / 3, bernsteinCoeff 3 p 3,
          cubicC2 p / Real.sqrt 6) ∈ rotatedSOC := by
  rw [mem_cubicGB_iff, cubic_rotatedSOC_iff_ineqs, cubicC1_def, cubicC2_def]
  have hs (a b : ℝ) : -2 * Real.sqrt (3 * a * b⁺) = -6 * Real.sqrt (a * b⁺ / 3) := by
    rw [mul_assoc 3, sqrt_three_mul_eq_three_mul_sqrt_div]; ring
  refine ⟨fun ⟨_, hp0, hp3, _, _⟩ ↦ ?_, fun ⟨hp0, hp3, hl2, _, hl1, _⟩ ↦ ?_⟩
  · have hl2 : 0 ≤ 3 * bernsteinCoeff 3 p 2 -
        (-2 * Real.sqrt (3 * bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺)) := by
      rw [hs]; linarith
    have hl1 : 0 ≤ 3 * bernsteinCoeff 3 p 1 -
        (-2 * Real.sqrt (3 * bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺)) := by
      rw [hs]; linarith
    exact ⟨hp0, hp3, hl2, gb_quad_ineq hp0 hl2, hl1, gb_quad_ineq hp3 hl1⟩
  · rw [hs] at hl1 hl2; exact ⟨hp, hp0, hp3, by linarith, by linarith⟩
/-- Every polynomial in $\mathcal{GB}$ is nonnegative on $[0, 1]$. -/
theorem cubicGB_subset_cubicP : cubicGB ⊆ cubicP := fun p hp ↦
  let hdeg := (mem_cubicGB_iff.mp hp).1
  (mem_cubicP_iff_exists_rotatedSOC hdeg).mpr ⟨cubicC1 p, cubicC2 p,
    (cubicC1_cubicC2_mem_rotatedSOC hdeg).mp hp⟩
/-- Strict inclusion $\mathcal{NB} \subsetneq \mathcal{GB}$, witnessed by `cubicExamplePoly`. -/
theorem cubicNB_ssubset_cubicGB : cubicNB ⊂ cubicGB := by
  refine ssubset_iff_subset_not_subset.mpr ⟨cubicNB_subset_cubicGB, fun hsub ↦ ?_⟩
  refine bernsteinCoeff_cubicExamplePoly.2.2.1 (hsub ?_)
  rw [cubicExamplePoly_eq, mem_cubicGB_iff, bernsteinCoeff_cubicOfBernstein_zero,
    bernsteinCoeff_cubicOfBernstein_one, bernsteinCoeff_cubicOfBernstein_two,
    bernsteinCoeff_cubicOfBernstein_three, posPart_eq_zero.mpr (by norm_num),
    posPart_eq_self.mpr (by norm_num), show (1 : ℝ) * 3 / 3 = 1 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  exact ⟨cubicOfBernstein_mem_degreeLE _ _ _ _, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- Strict inclusion $\mathcal{GB} \subsetneq \mathcal{P}$, witnessed by $(1 - 2 X)^2$. -/
theorem cubicGB_ssubset_cubicP : cubicGB ⊂ cubicP := by
  refine ssubset_iff_subset_not_subset.mpr ⟨cubicGB_subset_cubicP, fun hsub ↦ ?_⟩
  have hexp : ((1 - 2 * X : ℝ[X]) ^ 2) = cubicOfBernstein 1 (-1 / 3) (-1 / 3) 1 := by
    apply Polynomial.funext; intro x; rw [eval_cubicOfBernstein]; simp; ring
  have hmemP : ((1 - 2 * X : ℝ[X]) ^ 2) ∈ cubicP := mem_cubicP_iff.mpr
    ⟨hexp ▸ cubicOfBernstein_mem_degreeLE _ _ _ _, fun x _ ↦ by simp [sq_nonneg]⟩
  have hnotGB : ((1 - 2 * X : ℝ[X]) ^ 2) ∉ cubicGB := by
    rw [hexp, mem_cubicGB_iff, bernsteinCoeff_cubicOfBernstein_one,
      bernsteinCoeff_cubicOfBernstein_two, posPart_eq_zero.mpr (by norm_num)]; norm_num
  exact hnotGB (hsub hmemP)
/-- The set $\mathcal{GB}$ is not convex, witnessed on $p_0 = p_3 = 1$. -/
theorem not_convex_cubicGB : ¬ Convex ℝ cubicGB := by
  intro hconv
  have hsq : Real.sqrt (1 * (3 / 4 : ℝ) / 3) = 1 / 2 := by
    rw [show (1 : ℝ) * (3 / 4) / 3 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmem1 : cubicOfBernstein 1 (-1) (3 / 4) 1 ∈ cubicGB := by
    rw [mem_cubicGB_iff, bernsteinCoeff_cubicOfBernstein_zero, bernsteinCoeff_cubicOfBernstein_one,
      bernsteinCoeff_cubicOfBernstein_two, bernsteinCoeff_cubicOfBernstein_three,
      posPart_eq_zero.mpr (by norm_num), posPart_eq_self.mpr (by norm_num), hsq]
    exact ⟨cubicOfBernstein_mem_degreeLE _ _ _ _, by norm_num⟩
  have hmem2 : cubicOfBernstein 1 (3 / 4) (-1) 1 ∈ cubicGB := by
    rw [mem_cubicGB_iff, bernsteinCoeff_cubicOfBernstein_zero, bernsteinCoeff_cubicOfBernstein_one,
      bernsteinCoeff_cubicOfBernstein_two, bernsteinCoeff_cubicOfBernstein_three,
      posPart_eq_self.mpr (by norm_num), posPart_eq_zero.mpr (by norm_num), hsq]
    exact ⟨cubicOfBernstein_mem_degreeLE _ _ _ _, by norm_num⟩
  have hdeg1 := cubicOfBernstein_mem_degreeLE 1 (-1) (3 / 4) 1
  have hdeg2 := cubicOfBernstein_mem_degreeLE 1 (3 / 4) (-1) 1
  have hmid := hconv hmem1 hmem2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hm (i : ℤ) := bernsteinCoeff_add (Submodule.smul_mem _ (1 / 2 : ℝ) hdeg1)
    (Submodule.smul_mem _ (1 / 2 : ℝ) hdeg2) i
  rw [mem_cubicGB_iff, hm 1, hm 2, bernsteinCoeff_smul _ hdeg1, bernsteinCoeff_smul _ hdeg2,
    bernsteinCoeff_smul _ hdeg1, bernsteinCoeff_smul _ hdeg2, bernsteinCoeff_cubicOfBernstein_one,
    bernsteinCoeff_cubicOfBernstein_one, bernsteinCoeff_cubicOfBernstein_two,
    bernsteinCoeff_cubicOfBernstein_two, posPart_eq_zero.mpr (by norm_num)] at hmid
  norm_num at hmid
/-- For any $p \in \mathcal{GB} \setminus \mathcal{NB}$, either ($p_1 < 0 < p_2$ and $0 < p_0$) or
($p_2 < 0 < p_1$ and $0 < p_3$). -/
theorem mem_cubicGB_diff_cubicNB_cases {p : ℝ[X]} (hp : p ∈ cubicGB \ cubicNB) :
    (bernsteinCoeff 3 p 1 < 0 ∧ 0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 2) ∨
      (bernsteinCoeff 3 p 2 < 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧ 0 < bernsteinCoeff 3 p 1) := by
  rcases hp with ⟨hpGB, hpNB⟩; obtain ⟨hdeg, hp0, hp3, hp2_ge, hp1_ge⟩ := mem_cubicGB_iff.mp hpGB
  rw [mem_cubicNB_iff_four] at hpNB
  have hpos {a b : ℝ} (ha : 0 ≤ a) (h : 0 < Real.sqrt (a * b⁺ / 3)) : 0 < a ∧ 0 < b := by
    have hprod : 0 < a * b⁺ / 3 := by
      by_contra hle; rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hle)] at h; linarith
    refine ⟨lt_of_le_of_ne ha (fun h0 ↦ by rw [← h0] at hprod; norm_num at hprod), ?_⟩
    by_contra hle; rw [posPart_eq_zero.mpr (le_of_not_gt hle)] at hprod; norm_num at hprod
  by_cases hp1_nn : 0 ≤ bernsteinCoeff 3 p 1
  · have hp2_lt : bernsteinCoeff 3 p 2 < 0 := by
      by_contra h; exact hpNB ⟨hdeg, hp0, hp1_nn, le_of_not_gt h, hp3⟩
    exact Or.inr ⟨hp2_lt, hpos hp3 (by linarith)⟩
  · exact Or.inl ⟨lt_of_not_ge hp1_nn, hpos hp0 (by linarith)⟩
/-! ### 5. Parameterized Decision Family $S(f)$ and Maximality of $f^*$ -/
/-- Optimal geometric-mean decision rule $f^*(z_1, z_2) = -2\sqrt{3 (z_1)_+ (z_2)_+}$. -/
def cubicStarFn (z₁ z₂ : ℝ) : ℝ := -2 * Real.sqrt (3 * z₁⁺ * z₂⁺)
/-- Definitional unfolding of `cubicStarFn`. -/
lemma cubicStarFn_def (z₁ z₂ : ℝ) :
    cubicStarFn z₁ z₂ = -2 * Real.sqrt (3 * z₁⁺ * z₂⁺) := by rfl
/-- Parameterized family $S(f)$ certified by $c_1 = f(p_0, p_2)$ and $c_2 = f(p_3, p_1)$. -/
def cubicParamSet (f : ℝ → ℝ → ℝ) : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
  (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / 3,
    f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
  (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3, bernsteinCoeff 3 p 3,
    f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / Real.sqrt 6) ∈ rotatedSOC}
/-- Definitional unfolding of `cubicParamSet`. -/
lemma cubicParamSet_def (f : ℝ → ℝ → ℝ) : cubicParamSet f = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
    (bernsteinCoeff 3 p 0,
      bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / 3,
      f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
    (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3,
      bernsteinCoeff 3 p 3,
      f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / Real.sqrt 6) ∈ rotatedSOC} := by rfl
/-- Membership characterization for `cubicParamSet`. -/
@[simp, grind =] theorem mem_cubicParamSet_iff {f : ℝ → ℝ → ℝ} {p : ℝ[X]} :
    p ∈ cubicParamSet f ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ (bernsteinCoeff 3 p 0,
        bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / 3,
        f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3,
        bernsteinCoeff 3 p 3,
        f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) / Real.sqrt 6) ∈ rotatedSOC := by rfl
/-- At the zero decision function $f = 0$, $S(0) = \mathcal{NB}$. -/
theorem cubicParamSet_zero : cubicParamSet (fun _ _ ↦ 0) = cubicNB := by
  ext p; rw [mem_cubicParamSet_iff, mem_cubicNB_iff_rotatedSOC_zero]
/-- At the geometric-mean decision function $f^*$, $S(f^*) = \mathcal{GB}$. -/
theorem cubicParamSet_cubicStarFn : cubicParamSet cubicStarFn = cubicGB := by
  ext p; rw [mem_cubicParamSet_iff]
  have hc (q : ℝ[X]) (hq0 : 0 ≤ bernsteinCoeff 3 q 0) (hq3 : 0 ≤ bernsteinCoeff 3 q 3) :
      cubicStarFn (bernsteinCoeff 3 q 0) (bernsteinCoeff 3 q 2) = cubicC1 q ∧
        cubicStarFn (bernsteinCoeff 3 q 3) (bernsteinCoeff 3 q 1) = cubicC2 q :=
    ⟨by rw [cubicStarFn_def, cubicC1_def, posPart_eq_self.mpr hq0],
      by rw [cubicStarFn_def, cubicC2_def, posPart_eq_self.mpr hq3]⟩
  refine ⟨fun ⟨hp, h1, h2⟩ ↦ ?_, fun hpGB ↦ ?_⟩
  · obtain ⟨e1, e2⟩ := hc p (mem_rotatedSOC_iff.mp h1).1 (mem_rotatedSOC_iff.mp h2).2.1
    rw [e1, e2] at h1 h2; exact (cubicC1_cubicC2_mem_rotatedSOC hp).mpr ⟨h1, h2⟩
  · obtain ⟨hp, hp0, hp3, _, _⟩ := mem_cubicGB_iff.mp hpGB; obtain ⟨e1, e2⟩ := hc p hp0 hp3
    rw [e1, e2]; exact ⟨hp, (cubicC1_cubicC2_mem_rotatedSOC hp).mp hpGB⟩
private lemma comp_one_sub_X_mem_cubicParamSet {f : ℝ → ℝ → ℝ} {p : ℝ[X]}
    (hp : p ∈ cubicParamSet f) : p.comp (1 - X) ∈ cubicParamSet f := by
  obtain ⟨hdeg, h1, h2⟩ := mem_cubicParamSet_iff.mp hp
  rw [mem_cubicParamSet_iff, show bernsteinCoeff 3 (p.comp (1 - X)) 0 = bernsteinCoeff 3 p 3 by
      simpa using bernsteinCoeff_flip hdeg 0,
    show bernsteinCoeff 3 (p.comp (1 - X)) 1 = bernsteinCoeff 3 p 2 by
      simpa using bernsteinCoeff_flip hdeg 1,
    show bernsteinCoeff 3 (p.comp (1 - X)) 2 = bernsteinCoeff 3 p 1 by
      simpa using bernsteinCoeff_flip hdeg 2,
    show bernsteinCoeff 3 (p.comp (1 - X)) 3 = bernsteinCoeff 3 p 0 by
      simpa using bernsteinCoeff_flip hdeg 3]
  exact ⟨comp_one_sub_X_mem_degreeLE hdeg, swap_mem_rotatedSOC h2, swap_mem_rotatedSOC h1⟩
/-- Membership in $S(f)$ is invariant under $p(X) \mapsto p(1 - X)$ for every $f$. -/
theorem comp_one_sub_X_mem_cubicParamSet_iff (f : ℝ → ℝ → ℝ) {p : ℝ[X]} :
    p.comp (1 - X) ∈ cubicParamSet f ↔ p ∈ cubicParamSet f := by
  refine ⟨fun h ↦ ?_, comp_one_sub_X_mem_cubicParamSet⟩
  have hinv : (p.comp (1 - X)).comp (1 - X) = p := by
    rw [Polynomial.comp_assoc, show (1 - X : ℝ[X]).comp (1 - X) = X by simp [Polynomial.sub_comp],
      Polynomial.comp_X]
  exact hinv ▸ comp_one_sub_X_mem_cubicParamSet h
/-- Variant family $\widetilde{S}(f)$ with $c_1 = f(p_0, p_2)$ and $c_2 = f(p_1, p_3)$. -/
def cubicParamSetEq13 (f : ℝ → ℝ → ℝ) : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
  (bernsteinCoeff 3 p 0, bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / 3,
    f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
  (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3, bernsteinCoeff 3 p 3,
    f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / Real.sqrt 6) ∈ rotatedSOC}
/-- Definitional unfolding of `cubicParamSetEq13`. -/
lemma cubicParamSetEq13_def (f : ℝ → ℝ → ℝ) :
    cubicParamSetEq13 f = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧ (bernsteinCoeff 3 p 0,
        bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / 3,
        f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3,
        bernsteinCoeff 3 p 3,
        f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / Real.sqrt 6) ∈ rotatedSOC} := by rfl
/-- Membership characterization for `cubicParamSetEq13`. -/
@[simp, grind =] theorem mem_cubicParamSetEq13_iff {f : ℝ → ℝ → ℝ} {p : ℝ[X]} :
    p ∈ cubicParamSetEq13 f ↔ p ∈ Polynomial.degreeLE ℝ 3 ∧ (bernsteinCoeff 3 p 0,
        bernsteinCoeff 3 p 2 - f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / 3,
        f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / Real.sqrt 6) ∈ rotatedSOC ∧
      (bernsteinCoeff 3 p 1 - f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) / 3,
        bernsteinCoeff 3 p 3,
        f (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3) / Real.sqrt 6) ∈ rotatedSOC := by rfl
/-- At $f^*$, `cubicParamSetEq13` equals $\mathcal{GB}$. -/
theorem cubicParamSetEq13_cubicStarFn : cubicParamSetEq13 cubicStarFn = cubicGB := by
  have hsymm (z₁ z₂ : ℝ) : cubicStarFn z₁ z₂ = cubicStarFn z₂ z₁ := by
    rw [cubicStarFn_def, cubicStarFn_def]; congr 2; ring
  rw [show cubicParamSetEq13 cubicStarFn = cubicParamSet cubicStarFn by
    ext p; simp [hsymm (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 3)], cubicParamSet_cubicStarFn]
/-- Counterexample showing `cubicParamSetEq13 f` is not preserved by $p(X) \mapsto p(1 - X)$. -/
theorem exists_not_flip_invariant_cubicParamSetEq13 :
    ∃ (f : ℝ → ℝ → ℝ) (p : ℝ[X]),
      p ∈ cubicParamSetEq13 f ∧ p.comp (1 - X) ∉ cubicParamSetEq13 f := by
  let f : ℝ → ℝ → ℝ := fun z₁ z₂ ↦ if z₁ = 1 ∧ z₂ = 3 then -6 else 0
  obtain ⟨hdeg, _, _, hsoc⟩ := bernsteinCoeff_cubicExamplePoly
  refine ⟨f, cubicExamplePoly, ?_, ?_⟩
  · rw [mem_cubicParamSetEq13_iff]; refine ⟨hdeg, ?_⟩
    rw [show f (bernsteinCoeff 3 cubicExamplePoly 0) (bernsteinCoeff 3 cubicExamplePoly 2) = -6 by
        rw [cubicExamplePoly_eq]; simp [f],
      show f (bernsteinCoeff 3 cubicExamplePoly 1) (bernsteinCoeff 3 cubicExamplePoly 3) = 0 by
        rw [cubicExamplePoly_eq]; simp [f]]
    exact hsoc
  · rw [mem_cubicParamSetEq13_iff]; rintro ⟨_, hsoc1, _⟩
    rw [bernsteinCoeff_flip hdeg 1, bernsteinCoeff_flip hdeg 2, bernsteinCoeff_flip hdeg 3,
      cubicExamplePoly_eq] at hsoc1
    norm_num [f, mem_rotatedSOC_iff] at hsoc1
private lemma boundary_cubic_mem_cubicGB_and_unique_c1 {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ∃ q ∈ cubicGB, bernsteinCoeff 3 q 0 = z₁ ∧ bernsteinCoeff 3 q 2 = z₂ ∧
      ∀ c₁ c₂ : ℝ,
        ((bernsteinCoeff 3 q 0, bernsteinCoeff 3 q 2 - c₂ / 3, c₁ / Real.sqrt 6) ∈ rotatedSOC ∧
          (bernsteinCoeff 3 q 1 - c₁ / 3, bernsteinCoeff 3 q 3, c₂ / Real.sqrt 6) ∈ rotatedSOC) →
        c₁ = cubicStarFn z₁ z₂ := by
  have hq1_np : -2 * Real.sqrt (z₁ * z₂ / 3) ≤ 0 := by linarith [Real.sqrt_nonneg (z₁ * z₂ / 3)]
  refine ⟨cubicOfBernstein z₁ (-2 * Real.sqrt (z₁ * z₂ / 3)) z₂ 0, ?_, by simp, by simp,
    fun c₁ c₂ hsoc ↦ ?_⟩
  · rw [mem_cubicGB_iff, bernsteinCoeff_cubicOfBernstein_zero, bernsteinCoeff_cubicOfBernstein_one,
      bernsteinCoeff_cubicOfBernstein_two, bernsteinCoeff_cubicOfBernstein_three,
      posPart_eq_zero.mpr hq1_np, posPart_eq_self.mpr hz₂.le]
    exact ⟨cubicOfBernstein_mem_degreeLE _ _ _ _, hz₁.le, le_rfl, by norm_num [hz₂.le], le_rfl⟩
  · obtain ⟨_, _, _, hquad1, hlin1, hquad2⟩ := cubic_rotatedSOC_iff_ineqs.mp hsoc
    rw [bernsteinCoeff_cubicOfBernstein_zero, bernsteinCoeff_cubicOfBernstein_two] at hquad1
    rw [bernsteinCoeff_cubicOfBernstein_one] at hlin1
    rw [bernsteinCoeff_cubicOfBernstein_three] at hquad2
    have hc2 : c₂ = 0 := by nlinarith [sq_nonneg c₂]
    rw [hc2, sub_zero] at hquad1
    have hstar_np : cubicStarFn z₁ z₂ ≤ 0 := by
      rw [cubicStarFn_def]; linarith [Real.sqrt_nonneg (3 * z₁⁺ * z₂⁺)]
    have hstar_eq : cubicStarFn z₁ z₂ = -6 * Real.sqrt (z₁ * z₂ / 3) := by
      rw [cubicStarFn_def, posPart_eq_self.mpr hz₁.le, posPart_eq_self.mpr hz₂.le, mul_assoc 3,
        sqrt_three_mul_eq_three_mul_sqrt_div]; ring
    have hstar_sq : (cubicStarFn z₁ z₂) ^ 2 = 12 * z₁ * z₂ := by
      rw [cubicStarFn_def, posPart_eq_self.mpr hz₁.le, posPart_eq_self.mpr hz₂.le,
        show (-2 * Real.sqrt (3 * z₁ * z₂)) ^ 2 = 4 * Real.sqrt (3 * z₁ * z₂) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]; ring
    exact le_antisymm (by linarith) (le_of_sq_le_sq_of_nonpos (by linarith) hstar_np)
/-- Maximality of $S(f^*)$ (contrapositive form) over $\mathcal{GB} \setminus \mathcal{NB}$. -/
theorem eq_cubicStarFn_or_eq_of_cubicParamSet_subset {f : ℝ → ℝ → ℝ}
    (hsub : cubicParamSet cubicStarFn ⊆ cubicParamSet f) {p : ℝ[X]} (hp : p ∈ cubicGB \ cubicNB) :
    f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) =
        cubicStarFn (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ∨
      f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) =
        cubicStarFn (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) := by
  have heq {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) : f z₁ z₂ = cubicStarFn z₁ z₂ := by
    obtain ⟨q, hq, hq0, hq2, hu⟩ := boundary_cubic_mem_cubicGB_and_unique_c1 hz₁ hz₂
    obtain ⟨_, h1, h2⟩ := mem_cubicParamSet_iff.mp (hsub (cubicParamSet_cubicStarFn.symm ▸ hq))
    simpa [hq0, hq2] using hu _ _ ⟨h1, h2⟩
  exact (mem_cubicGB_diff_cubicNB_cases hp).imp (fun ⟨_, h0, h2⟩ ↦ heq h0 h2)
    (fun ⟨_, h3, h1⟩ ↦ heq h3 h1)
/-- Maximality of $S(f^*)$ over $\mathcal{GB} \setminus \mathcal{NB}$. -/
theorem cubicParamSet_not_subset_of_ne {f : ℝ → ℝ → ℝ}
    (hex : ∃ p ∈ cubicGB \ cubicNB,
      f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ≠
          cubicStarFn (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ∧
        f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) ≠
          cubicStarFn (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1)) :
    ¬ cubicParamSet cubicStarFn ⊆ cubicParamSet f := fun hsub ↦
  let ⟨_, hp, hne1, hne2⟩ := hex
  (eq_cubicStarFn_or_eq_of_cubicParamSet_subset hsub hp).elim hne1 hne2
/-- Contrapositive maximality of $\widetilde{S}(f^*)$ over $\mathcal{GB} \setminus \mathcal{NB}$. -/
theorem eq_cubicStarFn_or_eq_of_cubicParamSetEq13_subset {f : ℝ → ℝ → ℝ}
    (hsub : cubicParamSetEq13 cubicStarFn ⊆ cubicParamSetEq13 f) {p : ℝ[X]}
    (hp : p ∈ cubicGB \ cubicNB) :
    f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) =
        cubicStarFn (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ∨
      f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) =
        cubicStarFn (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) := by
  have heq {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) : f z₁ z₂ = cubicStarFn z₁ z₂ := by
    obtain ⟨q, hq, hq0, hq2, hu⟩ := boundary_cubic_mem_cubicGB_and_unique_c1 hz₁ hz₂
    obtain ⟨_, h1, h2⟩ :=
      mem_cubicParamSetEq13_iff.mp (hsub (cubicParamSetEq13_cubicStarFn.symm ▸ hq))
    simpa [hq0, hq2] using hu _ _ ⟨h1, h2⟩
  exact (mem_cubicGB_diff_cubicNB_cases hp).imp (fun ⟨_, h0, h2⟩ ↦ heq h0 h2)
    (fun ⟨_, h3, h1⟩ ↦ heq h3 h1)
/-- Maximality of $\widetilde{S}(f^*)$ over $\mathcal{GB} \setminus \mathcal{NB}$. -/
theorem cubicParamSetEq13_not_subset_of_ne {f : ℝ → ℝ → ℝ}
    (hex : ∃ p ∈ cubicGB \ cubicNB,
      f (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ≠
          cubicStarFn (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 2) ∧
        f (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1) ≠
          cubicStarFn (bernsteinCoeff 3 p 3) (bernsteinCoeff 3 p 1)) :
    ¬ cubicParamSetEq13 cubicStarFn ⊆ cubicParamSetEq13 f := fun hsub ↦
  let ⟨_, hp, hne1, hne2⟩ := hex
  (eq_cubicStarFn_or_eq_of_cubicParamSetEq13_subset hsub hp).elim hne1 hne2
end
end
end Papers.arxiv_2309_10675
