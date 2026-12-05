module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.QuadraticFormAndSpherical
public import Papers.arxiv_2305_07434.CentralComputation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2305_07434.CdfToPdf
import Papers.arxiv_2305_07434.ComplexLaplace

/-!
# Kent's Complex Bingham Formula, Coalescence, and Section 5 Evaluation

Formalizes §3.3 (Kent's complex Bingham formula `eqn:complex:Bingh`, pairwise coalescence limits
from §2.1, and refutations of the two printed sign expressions in `eqn:complex:Bingh`), the
corresponding closed-form CDF for distinct-rate exponential linear combinations, and the §5
closed-form PDF and CDF evaluation for `θ₂ = (5/6, 5/6, 5/3, 5/3, 5, 5)` in `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex`).

## Main declarations

* `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_exp_sum_eq`: closed-form PDF of a central
  degree-two linear combination with distinct positive weights via Lagrange interpolation and
  Laplace uniqueness.
* `Papers.«arxiv-2305.07434».complexBingham_kent_formula`: Kent's complex Bingham normalizing
  constant formula for arbitrary distinct real diagonal eigenvalues.
* `Papers.«arxiv-2305.07434».chiSquaredLinCombMeasure_Iic_exp_sum_eq`: closed-form CDF for a
  central degree-two linear combination with distinct positive weights via Equation `(3)`.
* `Papers.«arxiv-2305.07434».complexBingham_coalescence_fin_four`: connection between
  `tendsto_branchCutIntegral_onepair` and Kent's formula for `k = 2` (`p = 4`), including the
  explicit `(-1)^1` sign cancellation and joint coalescence limit.
* `Papers.«arxiv-2305.07434».complexBingham_kent_printed_disproof`: concrete disproof of both
  printed expressions in `eqn:complex:Bingh` at `k = 2, θ = ![1, 2]`.
* `Papers.«arxiv-2305.07434».section_five_theta2_pdf_eq`,
  `Papers.«arxiv-2305.07434».section_five_theta2_cdf_eq`: exact §5 closed-form PDF and CDF for
  `θ₂ = ![5 / 6, 5 / 3, 5]` (`n = ![2, 2, 2], γ = 0`).

## Source correspondence

* `Univariate_integral_reduced.tex:1071-1085` (`eqn:complex:Bingh`, §3.3)
* `Univariate_integral_reduced.tex:1398-1399` (§5 numerical case `θ₂`)

## Formalization notes

* Equation `(15)` (`eqn:complex:Bingh`, `Univariate_integral_reduced.tex:1082`) prints two
  expressions for `C(θ)`: the first includes an extraneous `(-1)^{r+1}` factor (which already
  cancels against the negative factors in `∏_{i ≠ r} (θ_i - θ_r)` upon coalescence), and the
  second replaces `(θ_i - θ_r)` by `(θ_r - θ_i)` without `(-1)^{k-1}` (negating the result for
  even `k`). Both are refuted at `k = 2, θ = ![1, 2]` in `complexBingham_kent_printed_disproof`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Closed-Form Density via Lagrange Interpolation and Kent's Formula (`§3.3`) -/

section KentComplexBingham

private lemma lagrange_inv_prod_add_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hinj : Function.Injective θ) (n : ℕ) :
    (∏ i : ι, (θ i + (n : ℝ)))⁻¹ =
      ∑ r : ι, (∏ i ∈ Finset.univ.erase r, (θ i - θ r))⁻¹ * (θ r + (n : ℝ))⁻¹ := by
  let v : ι → ℝ := fun i ↦ -(θ i)
  have hv : Set.InjOn v (Finset.univ : Finset ι) := fun i _ j _ hij ↦ hinj (neg_inj.mp hij)
  have hLag : Polynomial.eval (n : ℝ) (Lagrange.interpolate Finset.univ v 1) = 1 := by
    rw [Lagrange.interpolate_one hv Finset.univ_nonempty, Polynomial.eval_one]
  rw [Lagrange.interpolate_eq_sum (s := Finset.univ) (v := v) 1,
    Polynomial.eval_finsetSum] at hLag
  have hden : ∀ i : ι, 0 < θ i + (n : ℝ) := fun i ↦ by
    linarith [hθ i, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsum_eq : ∑ r : ι, (∏ i ∈ Finset.univ.erase r, (θ i - θ r))⁻¹ *
      ((∏ i : ι, (θ i + (n : ℝ))) * (θ r + (n : ℝ))⁻¹) = 1 := by
    rw [← hLag]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Pi.one_apply, one_div]
    rw [Finset.prod_congr rfl fun i _ ↦ show v r - v i = θ i - θ r by dsimp [v]; ring,
      Finset.prod_congr rfl fun i _ ↦ show (n : ℝ) - v i = θ i + (n : ℝ) by dsimp [v]; ring,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ θ i + (n : ℝ)) (Finset.mem_univ r),
      mul_right_comm (θ r + (n : ℝ)) _ (θ r + (n : ℝ))⁻¹, mul_inv_cancel₀ (hden r).ne', one_mul]
  have hfac : (∏ i : ι, (θ i + (n : ℝ))) *
      ∑ r : ι, (∏ i ∈ Finset.univ.erase r, (θ i - θ r))⁻¹ * (θ r + (n : ℝ))⁻¹ = 1 := by
    rw [Finset.mul_sum, ← hsum_eq]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  exact (eq_inv_of_mul_eq_one_right hfac).symm

private lemma integrableOn_exp_sum_term {ι : Type*} (θ : ι → ℝ) (hθ : ∀ i, 0 < θ i)
    (n : ℕ) (r : ι) (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (Real.exp (-(θ r * s)) / c))
      (Ioi 0) := by
  have ha : -(θ r + (n : ℝ)) < 0 := by linarith [hθ r, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (Real.exp (-(θ r * s)) / c)) =
      fun s : ℝ ↦ c⁻¹ * Real.exp (-(θ r + (n : ℝ)) * s) from funext fun s ↦ by
    rw [div_eq_mul_inv, mul_comm (Real.exp (-(θ r * s))) c⁻¹, ← mul_assoc, mul_comm _ c⁻¹,
      mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact (integrableOn_exp_mul_Ioi ha 0).const_mul c⁻¹

/-- Closed-form probability density of a positive linear combination of central chi-squared
random variables of degree two (`n_i = 2`, `γ_i = 0`) with distinct positive precision weights
`θ i > 0` (`Univariate_integral_reduced.tex:1082-1085`). -/
theorem chiSquaredLinCombPDFReal_exp_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hinj : Function.Injective θ) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ (fun _ ↦ 2) 0 s =
      (∏ i : ι, θ i) *
        ∑ r : ι, Real.exp (-(θ r * s)) / ∏ i ∈ Finset.univ.erase r, (θ i - θ r) := by
  let g : ℝ → ℝ := fun t ↦
    (∏ i : ι, θ i) * ∑ r : ι, Real.exp (-(θ r * t)) / ∏ i ∈ Finset.univ.erase r, (θ i - θ r)
  let h : ℝ → ℝ := fun t ↦ chiSquaredLinCombPDFReal θ (fun _ ↦ 2) 0 t - g t
  have hcont : ContinuousOn h (Ioi 0) :=
    (continuousOn_chiSquaredLinCombPDFReal_Ioi θ (fun _ ↦ 2) 0).sub
      (show Continuous g by fun_prop).continuousOn
  have hg_split : ∀ n : ℕ, (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * g t) = fun t : ℝ ↦
      (∏ i : ι, θ i) * ∑ r : ι, Real.exp (-(n : ℝ) * t) *
        (Real.exp (-(θ r * t)) / ∏ i ∈ Finset.univ.erase r, (θ i - θ r)) := fun n ↦ funext
    fun t ↦ by simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_n : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * g t) (Ioi 0) :=
    fun n ↦ by
      rw [hg_split n]
      exact (integrable_finsetSum Finset.univ fun r _ ↦
        integrableOn_exp_sum_term θ hθ n r _).const_mul _
  have hint_f : IntegrableOn (chiSquaredLinCombPDFReal θ (fun _ ↦ 2) 0) (Ioi 0) :=
    ((integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ
      (fun _ ↦ by norm_num : ∀ i, 0 < (2 : ℕ)) (0 : ι → ℝ)
      (fun i ↦ neg_lt_zero.mpr (hθ i))).congr
      (Filter.Eventually.of_forall fun t ↦ by simp)).integrableOn
  have hint : IntegrableOn h (Ioi 0) := hint_f.sub (by simpa using hint_n 0)
  have hmom : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t = 0 := fun n ↦ by
    have hnt : ∀ i : ι, -(θ i) < (n : ℝ) := fun i ↦
      lt_of_lt_of_le (neg_lt_zero.mpr (hθ i)) (Nat.cast_nonneg n)
    have hint_fn := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ
      (fun _ ↦ by norm_num : ∀ i, 0 < (2 : ℕ)) 0 hnt).integrableOn (s := Ioi (0 : ℝ))
    rw [show (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * h t) = fun t ↦ Real.exp (-(n : ℝ) * t) *
        chiSquaredLinCombPDFReal θ (fun _ ↦ 2) 0 t - Real.exp (-(n : ℝ) * t) * g t from
        funext fun t ↦ by dsimp [h]; ring,
      integral_sub hint_fn (hint_n n),
      integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ
        (fun _ ↦ by norm_num : ∀ i, 0 < (2 : ℕ)) 0 hnt]
    simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, Real.exp_zero,
      mul_one]
    have hI2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * g t = (∏ i : ι, θ i) *
        ∑ r : ι, (∏ i ∈ Finset.univ.erase r, (θ i - θ r))⁻¹ * (θ r + (n : ℝ))⁻¹ := by
      rw [hg_split n, integral_const_mul,
        integral_finsetSum Finset.univ fun r _ ↦ integrableOn_exp_sum_term θ hθ n r _]
      refine congrArg ((∏ i : ι, θ i) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      have ha : -(θ r + (n : ℝ)) < 0 := by linarith [hθ r, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [show (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) *
            (Real.exp (-(θ r * t)) / ∏ i ∈ Finset.univ.erase r, (θ i - θ r))) =
          fun t ↦ (∏ i ∈ Finset.univ.erase r, (θ i - θ r))⁻¹ *
            Real.exp (-(θ r + (n : ℝ)) * t) from funext fun t ↦ by
          rw [div_eq_mul_inv, mul_comm (Real.exp (-(θ r * t))) _, ← mul_assoc,
            mul_comm _ (_⁻¹), mul_assoc, ← Real.exp_add]; congr 2; ring,
        integral_const_mul, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero, div_neg,
        neg_div, neg_neg, one_div]
    rw [hI2, ← lagrange_inv_prod_add_eq_sum hθ hinj n, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    exact sub_eq_zero.mpr (Finset.prod_congr rfl fun i _ ↦ div_eq_mul_inv _ _)
  exact sub_eq_zero.mp
    (eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero hcont hint hmom s hs)

/-- **Kent's complex Bingham formula (`eqn:complex:Bingh`)**: for any distinct real diagonal
parameters `θ : ι → ℝ`, the complex Bingham normalizing constant on `S^{2|ι|-1} ⊂ ℂ^ι` equals
`2 π^{|ι|} ∑_r exp (-θ_r) / ∏_{i ≠ r} (θ_i - θ_r)` (`Univariate_integral_reduced.tex:1082`). -/
theorem complexBingham_kent_formula {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → ℝ) (hinj : Function.Injective θ) :
    complexBinghamConst (Matrix.diagonal fun i ↦ (θ i : ℂ)) =
      2 * Real.pi ^ (Fintype.card ι) *
        ∑ r : ι, Real.exp (-(θ r)) / ∏ i ∈ Finset.univ.erase r, (θ i - θ r) := by
  let c : ℝ := 1 - Finset.univ.inf' Finset.univ_nonempty θ
  let θ' : ι → ℝ := fun i ↦ θ i + c
  have hθ' : ∀ i : ι, 0 < θ' i := fun i ↦ by
    have hm := Finset.inf'_le θ (Finset.mem_univ i); dsimp [θ', c]; linarith
  have hinj' : Function.Injective θ' := fun i j hij ↦ hinj (add_right_cancel hij)
  rw [complexBinghamConst_diagonal_eq_real]
  have hdiag : (Matrix.diagonal fun p : ι × Fin 2 ↦ θ' p.1) =
      (Matrix.diagonal fun p : ι × Fin 2 ↦ θ p.1) +
        c • (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) := by
    ext p q; by_cases hpq : p = q <;> simp [θ', hpq]
  have hshift := binghamConst_add_smul_one (Matrix.diagonal fun p : ι × Fin 2 ↦ θ p.1) c
  rw [← hdiag] at hshift
  have hbing : binghamConst (Matrix.diagonal fun p : ι × Fin 2 ↦ θ p.1) =
      Real.exp c * binghamConst (Matrix.diagonal fun p : ι × Fin 2 ↦ θ' p.1) := by
    rw [hshift, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  let e : (Σ _ : ι, Fin 2) ≃ ι × Fin 2 := Equiv.sigmaEquivProd ι (Fin 2)
  have heq_sigma : binghamConst (Matrix.diagonal fun p : ι × Fin 2 ↦ θ' p.1) =
      binghamConst (Matrix.diagonal fun p : Σ _ : ι, Fin 2 ↦ θ' p.1) := by
    have hfb := fisherBinghamConst_diagonal_equiv e (fun q : ι × Fin 2 ↦ θ' q.1) 0
    rw [show (fun q : ι × Fin 2 ↦ θ' q.1) ∘ e = fun p : Σ _ : ι, Fin 2 ↦ θ' p.1 from rfl,
      show (WithLp.toLp 2 ((0 : ι × Fin 2 → ℝ) ∘ e)) = 0 from by ext p; simp,
      show (WithLp.toLp 2 (0 : ι × Fin 2 → ℝ)) = 0 from by ext q; simp,
      ← binghamConst_def, ← binghamConst_def] at hfb
    exact hfb.symm
  rw [hbing, heq_sigma,
    binghamConst_eq_chiSquaredLinCombPDFReal_one hθ' (fun _ ↦ by norm_num : ∀ i, 0 < (2 : ℕ)),
    chiSquaredLinCombPDFReal_exp_sum_eq hθ' hinj' one_pos]
  have hcard : (∑ i : ι, ((2 : ℕ) : ℝ)) / 2 = (Fintype.card ι : ℝ) := by simp
  have hprod_theta : (∏ i : ι, θ' i ^ (((2 : ℕ) : ℝ) / 2)) = ∏ i : ι, θ' i :=
    Finset.prod_congr rfl fun i _ ↦ by norm_num
  have hprod_ne : (∏ i : ι, θ' i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hθ' i).ne'
  rw [hcard, hprod_theta, Real.rpow_natCast, one_div,
    show Real.exp c * (2 * Real.pi ^ Fintype.card ι * (∏ i : ι, θ' i)⁻¹ *
      ((∏ i : ι, θ' i) * ∑ r : ι, Real.exp (-(θ' r * 1)) /
        ∏ i ∈ Finset.univ.erase r, (θ' i - θ' r))) =
      2 * Real.pi ^ Fintype.card ι * (((∏ i : ι, θ' i)⁻¹ * ∏ i : ι, θ' i) *
        (Real.exp c * ∑ r : ι, Real.exp (-(θ' r)) /
          ∏ i ∈ Finset.univ.erase r, (θ' i - θ' r))) by simp only [mul_one]; ring,
    inv_mul_cancel₀ hprod_ne, one_mul, Finset.mul_sum]
  refine congrArg (2 * Real.pi ^ Fintype.card ι * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Finset.prod_congr rfl fun i _ ↦ show θ' i - θ' r = θ i - θ r by dsimp [θ']; ring,
    mul_div_assoc', ← Real.exp_add]
  congr 2; dsimp [θ']; ring

/-- Closed-form cumulative distribution function (`§3.3`, `Univariate_integral_reduced.tex:1085`)
for a positive linear combination of central degree-two chi-squared random variables with distinct
positive precision weights `θ i > 0`, derived via Equation `(3)`
(`chiSquaredLinCombMeasure_Iic_eq_pdf`). -/
theorem chiSquaredLinCombMeasure_Iic_exp_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hinj : Function.Injective θ)
    {x : ℝ} (hx : 0 < x) :
    (chiSquaredLinCombMeasure θ (fun _ ↦ (2 : ℝ)) 0 (Iic x)).toReal =
      1 - (∏ i : ι, θ i) *
        ∑ r : ι, Real.exp (-(θ r * x)) / (θ r * ∏ i ∈ Finset.univ.erase r, (θ i - θ r)) := by
  have hcdf := chiSquaredLinCombMeasure_Iic_eq_pdf hθ (fun _ ↦ by norm_num : ∀ i, 0 < (2 : ℕ))
    0 one_pos hx
  have hl0 : (fun i : ι ↦ (⟨(0 : ι → ℝ) i ^ 2 / (2 * θ i),
      div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩ : ℝ≥0)) = 0 := by ext i; simp
  rw [show (fun i : ι ↦ ((2 : ℕ) : ℝ)) = fun _ ↦ (2 : ℝ) from rfl, hl0] at hcdf
  refine hcdf.trans ?_
  have haug_pos : ∀ k : Fin 1 ⊕ ι, 0 < cdfAugTheta 1 θ k := by
    rintro (a | i)
    · simp [cdfAugTheta_def]
    · simp [cdfAugTheta_def]; linarith [hθ i]
  have haug_inj : Function.Injective (cdfAugTheta 1 θ) := by
    rintro (a | i) (b | j) hab <;> simp only [cdfAugTheta_def, Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exfalso; linarith [hθ j]
    · exfalso; linarith [hθ i]
    · exact congrArg Sum.inr (hinj (by linarith))
  rw [show cdfAugDeg (fun _ : ι ↦ 2) = fun _ ↦ 2 from funext fun k ↦ by
        cases k <;> simp [cdfAugDeg_def],
    show cdfAugGamma (0 : ι → ℝ) = 0 from funext fun k ↦ by cases k <;> simp [cdfAugGamma_def],
    chiSquaredLinCombPDFReal_exp_sum_eq haug_pos haug_inj hx]
  have hprod_aug : (∏ k : Fin 1 ⊕ ι, cdfAugTheta 1 θ k) = ∏ i : ι, (θ i + 1) := by
    rw [Fintype.prod_sum_type, Fin.prod_univ_one]; simp [cdfAugTheta_def]
  have hprod_ratio : (∏ i : ι, (θ i / (θ i + 1)) ^ (((2 : ℕ) : ℝ) / 2)) =
      (∏ i : ι, θ i) / (∏ i : ι, (θ i + 1)) := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by norm_num
  have hprod_pos : (∏ i : ι, (θ i + 1)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ by linarith [hθ i]).ne'
  have hprod_θ_pos : (∏ i : ι, θ i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hθ i).ne'
  have h_erase_inl : (Finset.univ.erase (Sum.inl (0 : Fin 1)) : Finset (Fin 1 ⊕ ι)) =
      Finset.univ.image Sum.inr := by
    ext k; rcases k with a | i
    · simp [Fin.eq_zero a]
    · simp
  have h_erase_inr : ∀ r : ι, (Finset.univ.erase (Sum.inr r) : Finset (Fin 1 ⊕ ι)) =
      insert (Sum.inl (0 : Fin 1)) ((Finset.univ.erase r).image Sum.inr) := by
    intro r; ext k; rcases k with a | i
    · simp [Fin.eq_zero a]
    · simp [eq_comm]
  have hsum_aug :
      (∑ k : Fin 1 ⊕ ι, Real.exp (-(cdfAugTheta 1 θ k * x)) /
          ∏ j ∈ Finset.univ.erase k, (cdfAugTheta 1 θ j - cdfAugTheta 1 θ k)) =
        Real.exp (-x) / (∏ i : ι, θ i) -
          Real.exp (-x) * ∑ r : ι, Real.exp (-(θ r * x)) /
            (θ r * ∏ i ∈ Finset.univ.erase r, (θ i - θ r)) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    have hfirst : Real.exp (-(cdfAugTheta 1 θ (Sum.inl 0) * x)) /
          ∏ j ∈ Finset.univ.erase (Sum.inl (0 : Fin 1)),
            (cdfAugTheta 1 θ j - cdfAugTheta 1 θ (Sum.inl 0)) =
        Real.exp (-x) / (∏ i : ι, θ i) := by
      rw [h_erase_inl, Finset.prod_image (fun i _ j _ h ↦ Sum.inr.inj h)]
      simp [cdfAugTheta_def]
    have hrest :
        (∑ r : ι, Real.exp (-(cdfAugTheta 1 θ (Sum.inr r) * x)) /
            ∏ j ∈ Finset.univ.erase (Sum.inr r),
              (cdfAugTheta 1 θ j - cdfAugTheta 1 θ (Sum.inr r))) =
          -(Real.exp (-x) * ∑ r : ι, Real.exp (-(θ r * x)) /
            (θ r * ∏ i ∈ Finset.univ.erase r, (θ i - θ r))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h_erase_inr r, Finset.prod_insert (by simp),
        Finset.prod_image (fun i _ j _ h ↦ Sum.inr.inj h)]
      have hden_r : (cdfAugTheta 1 θ (Sum.inl 0) - cdfAugTheta 1 θ (Sum.inr r)) *
            ∏ i ∈ Finset.univ.erase r,
              (cdfAugTheta 1 θ (Sum.inr i) - cdfAugTheta 1 θ (Sum.inr r)) =
          -(θ r * ∏ i ∈ Finset.univ.erase r, (θ i - θ r)) := by
        simp only [cdfAugTheta_def, Sum.elim_inl, Sum.elim_inr]
        rw [Finset.prod_congr rfl fun i _ ↦ show θ i + 1 - (θ r + 1) = θ i - θ r by ring]; ring
      rw [hden_r, show Real.exp (-(cdfAugTheta 1 θ (Sum.inr r) * x)) =
          Real.exp (-x) * Real.exp (-(θ r * x)) by
        simp only [cdfAugTheta_def, Sum.elim_inr, ← Real.exp_add]; congr 1; ring]; ring
    rw [hfirst, hrest, sub_eq_add_neg]
  rw [hprod_aug, hprod_ratio, hsum_aug,
    show Real.exp (-∑ i : ι, (0 : ι → ℝ) i ^ 2 * 1 / (4 * θ i * (θ i + 1))) = 1 by simp,
    mul_one, div_one, mul_one]
  have hre : ∀ A : ℝ, (∏ i : ι, (θ i + 1)) * (Real.exp (-x) / (∏ i : ι, θ i) -
        Real.exp (-x) * A) * Real.exp x * ((∏ i : ι, θ i) / ∏ i : ι, (θ i + 1)) =
      (Real.exp (-x) * Real.exp x) * (1 - (∏ i : ι, θ i) * A) := fun A ↦ by
    field_simp [hprod_pos, hprod_θ_pos]
  rw [hre, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end KentComplexBingham

/-! ### 2. Coalescence Limit for `k = 2` (`p = 4`) and Printed Disproof (`eqn:complex:Bingh`) -/

section CoalescenceAndDisproof

private lemma strictMono_fin4 {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono ![a, b, c, d] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Connection between `tendsto_branchCutIntegral_onepair` (`§2.1`) and Kent's complex Bingham
formula (`eqn:complex:Bingh`) for `k = 2` (`p = 4`) at `a < b`:
1. The first branch-cut integral (`k = 0`) coalesces via `tendsto_branchCutIntegral_onepair` to
   `π exp(-a) / √((b - a)(b + ε - a))`, which approaches `π exp(-a) / (b - a)` as `ε → 0⁺`.
2. The second branch-cut integral (`k = 1`) coalesces via `tendsto_branchCutIntegral_onepair` to
   `π exp(-b) / √((a - b)(a + ε - b))`, which approaches `π exp(-b) / (b - a)` as `ε → 0⁺`.
3. Because `√((a - b)^2) = -(a - b) = b - a > 0`, the `(-1)^1` alternating branch-cut sign
   cancels the sign of `a - b`, recovering `complexBinghamConst (Matrix.diagonal ![a, b])` with
   no `(-1)^{r+1}` factor. -/
theorem complexBingham_coalescence_fin_four {a b : ℝ} (hab : a < b) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦ branchCutIntegral (Function.update ![a, (a + b) / 2, b, b + ε] 1
          (a + δ)) 0 1)
        (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b + ε - a))))) ∧
    Tendsto (fun ε : ℝ ↦ Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b + ε - a)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-a) / (b - a))) ∧
    (∀ ε : ℝ, 0 < ε → ε < b - a →
      Tendsto (fun δ : ℝ ↦ branchCutIntegral (Function.update ![a, a + ε, b, b + 1] 3
          (b + δ)) 1 1)
        (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a + ε - b))))) ∧
    Tendsto (fun ε : ℝ ↦ Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a + ε - b)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-b) / (b - a))) ∧
    (-1 : ℝ) ^ 1 * (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a - b))) =
      Real.pi * Real.exp (-b) / (a - b) ∧
    2 * Real.pi *
        ((-1 : ℝ) ^ 0 * (Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b - a))) +
          (-1 : ℝ) ^ 1 * (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a - b)))) =
      complexBinghamConst (Matrix.diagonal fun i : Fin 2 ↦ (![a, b] i : ℂ)) := by
  have hsqrt_pos : Real.sqrt ((b - a) * (b - a)) = b - a := by
    rw [← sq, Real.sqrt_sq (sub_pos.mpr hab).le]
  have hsqrt_neg : Real.sqrt ((a - b) * (a - b)) = -(a - b) := by
    rw [← sq, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hab)]
  have h1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦ branchCutIntegral (Function.update ![a, (a + b) / 2, b, b + ε] 1
          (a + δ)) 0 1)
        (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b + ε - a)))) := by
    intro ε hε
    have ht := tendsto_branchCutIntegral_onepair
      (strictMono_fin4 (by linarith : a < (a + b) / 2)
        (by linarith : (a + b) / 2 < b) (by linarith : b < b + ε)) (k := 0) (by decide) 1
    have hf0 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) =
        {2, 3} := by decide
    rw [hf0, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at ht; simpa using ht
  have h2 : Tendsto (fun ε : ℝ ↦ Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b + ε - a)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-a) / (b - a))) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b + ε - a))) 0 :=
      ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop))
        (by simpa [hsqrt_pos] using (sub_pos.mpr hab).ne')
    simpa [hsqrt_pos] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 : ∀ ε : ℝ, 0 < ε → ε < b - a →
      Tendsto (fun δ : ℝ ↦ branchCutIntegral (Function.update ![a, a + ε, b, b + 1] 3
          (b + δ)) 1 1)
        (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a + ε - b)))) := by
    intro ε hε hεb
    have ht := tendsto_branchCutIntegral_onepair
      (strictMono_fin4 (by linarith : a < a + ε)
        (by linarith : a + ε < b) (by linarith : b < b + 1)) (k := 1) (by decide) 1
    have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 1 ∧ i.val ≠ 2 * 1 + 1) =
        {0, 1} := by decide
    rw [hf1, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)] at ht; simpa using ht
  have h4 : Tendsto (fun ε : ℝ ↦ Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a + ε - b)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.exp (-b) / (b - a))) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a + ε - b))) 0 :=
      ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop))
        (by simpa [hsqrt_neg, neg_sub] using (sub_pos.mpr hab).ne')
    simpa [hsqrt_neg, neg_sub] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hab' : a - b ≠ 0 := (sub_neg.mpr hab).ne
  have h5 : (-1 : ℝ) ^ 1 * (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a - b))) =
      Real.pi * Real.exp (-b) / (a - b) := by rw [hsqrt_neg]; field_simp [hab']
  have h6 : 2 * Real.pi *
        ((-1 : ℝ) ^ 0 * (Real.pi * Real.exp (-a) / Real.sqrt ((b - a) * (b - a))) +
          (-1 : ℝ) ^ 1 * (Real.pi * Real.exp (-b) / Real.sqrt ((a - b) * (a - b)))) =
      complexBinghamConst (Matrix.diagonal fun i : Fin 2 ↦ (![a, b] i : ℂ)) := by
    have hinj : Function.Injective (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    rw [complexBingham_kent_formula ![a, b] hinj, Fintype.card_fin, Fin.sum_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [he0, he1, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsqrt_pos, hsqrt_neg]; field_simp [hba, hab']; ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma tendsto_trig_pair_integral {d : ℝ} (hd : 0 < d) (P : ℝ → ℝ → ℝ)
    (hP_cont : Continuous (fun q : ℝ × ℝ ↦ P q.1 q.2)) (hP0 : ∀ v, P 0 v = d * d)
    (hP_lb : ∀ δ ∈ Ioo (0 : ℝ) (d / 2), ∀ v, d * (d / 2) ≤ P δ v) :
    Tendsto (fun δ : ℝ ↦ ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-δ * Real.sin v ^ 2) / Real.sqrt (P δ v))
      (𝓝[>] 0) (𝓝 (Real.pi / 2 * (1 / d))) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmem : Ioo (0 : ℝ) (d / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
  rw [← show ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 / d) = Real.pi / 2 * (1 / d) by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
  simp_rw [intervalIntegral.integral_of_le hpi2]
  have hlb : 0 < Real.sqrt (d * (d / 2)) := Real.sqrt_pos.2 (mul_pos hd (by linarith))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ (Real.sqrt (d * (d / 2)))⁻¹) ?_ ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [hmem] with δ hδ
    refine (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (Real.continuous_sqrt.comp (hP_cont.comp (continuous_const.prodMk
        continuous_id)))) fun v _ ↦ (Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos hd (by linarith))
          (hP_lb δ hδ v))).ne').aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hmem] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    have hnum : Real.exp (-δ * Real.sin v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.1.le) (sq_nonneg _))
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), inv_eq_one_div]
    exact div_le_div₀ zero_le_one hnum hlb (Real.sqrt_le_sqrt (hP_lb δ hδ v))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hsq : Real.sqrt (P 0 v) = d := by rw [hP0 v, ← sq, Real.sqrt_sq hd.le]
    have hc : ContinuousAt (fun δ : ℝ ↦ Real.exp (-δ * Real.sin v ^ 2) / Real.sqrt (P δ v)) 0 :=
      ContinuousAt.div (Continuous.continuousAt (by fun_prop))
        (ContinuousAt.sqrt ((hP_cont.comp (continuous_id.prodMk continuous_const)).continuousAt))
        (by rw [hsq]; exact hd.ne')
    simpa [hsq] using hc.tendsto

/-- Simultaneous pairwise coalescence limit for `p = 4`: as `δ → 0⁺`, the alternating sum
`2 π (branchCutIntegral ![a, a + δ, b, b + δ] 0 1 - branchCutIntegral ![a, a + δ, b, b + δ] 1 1)`
converges to `complexBinghamConst (Matrix.diagonal ![a, b])`. -/
theorem tendsto_branchCutIntegral_sub_coalescence_fin_four {a b : ℝ} (hab : a < b) :
    Tendsto (fun δ : ℝ ↦ 2 * Real.pi *
        (branchCutIntegral ![a, a + δ, b, b + δ] 0 1 -
          branchCutIntegral ![a, a + δ, b, b + δ] 1 1))
      (𝓝[>] 0) (𝓝 (complexBinghamConst (Matrix.diagonal fun i : Fin 2 ↦ (![a, b] i : ℂ)))) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hmem : Ioo (0 : ℝ) ((b - a) / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
  have hm : ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) ((b - a) / 2) → StrictMono ![a, a + δ, b, b + δ] :=
    fun hδ ↦ strictMono_fin4 (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.1])
  let P₀ : ℝ → ℝ → ℝ := fun δ v ↦
    (b - (a + δ * Real.sin v ^ 2)) * (b + δ - (a + δ * Real.sin v ^ 2))
  let P₁ : ℝ → ℝ → ℝ := fun δ v ↦
    (a - (b + δ * Real.sin v ^ 2)) * (a + δ - (b + δ * Real.sin v ^ 2))
  have hv0 : ∀ δ, (![a, a + δ, b, b + δ] : Fin 4 → ℝ) 0 = a := fun _ ↦ rfl
  have hv1 : ∀ δ, (![a, a + δ, b, b + δ] : Fin 4 → ℝ) 1 = a + δ := fun _ ↦ rfl
  have hv2 : ∀ δ, (![a, a + δ, b, b + δ] : Fin 4 → ℝ) 2 = b := fun _ ↦ rfl
  have hv3 : ∀ δ, (![a, a + δ, b, b + δ] : Fin 4 → ℝ) 3 = b + δ := fun _ ↦ rfl
  have h0_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), branchCutIntegral ![a, a + δ, b, b + δ] 0 1 =
      2 * Real.exp (-a) * ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-δ * Real.sin v ^ 2) / Real.sqrt (P₀ δ v) := by
    filter_upwards [hmem] with δ hδ
    rw [branchCutIntegral_eq_trig (hm hδ) (k := 0) (by decide) 1]
    simp only [show (⟨2 * 0, by decide⟩ : Fin 4) = 0 by rfl,
      show (⟨2 * 0 + 1, by decide⟩ : Fin 4) = 1 by rfl, neg_mul, one_mul, hv0, hv1]
    refine congrArg (2 * Real.exp (-a) * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    have hf0 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) =
        {2, 3} := by decide
    rw [hf0, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), hv2, hv3,
      show a + δ - a = δ by ring,
      show b - a * Real.cos v ^ 2 - (a + δ) * Real.sin v ^ 2 = b - (a + δ * Real.sin v ^ 2) by
        linear_combination -a * Real.cos_sq_add_sin_sq v,
      show b + δ - a * Real.cos v ^ 2 - (a + δ) * Real.sin v ^ 2 =
        b + δ - (a + δ * Real.sin v ^ 2) by
        linear_combination -a * Real.cos_sq_add_sin_sq v]
  have h1_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), branchCutIntegral ![a, a + δ, b, b + δ] 1 1 =
      2 * Real.exp (-b) * ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-δ * Real.sin v ^ 2) / Real.sqrt (P₁ δ v) := by
    filter_upwards [hmem] with δ hδ
    rw [branchCutIntegral_eq_trig (hm hδ) (k := 1) (by decide) 1]
    simp only [show (⟨2 * 1, by decide⟩ : Fin 4) = 2 by rfl,
      show (⟨2 * 1 + 1, by decide⟩ : Fin 4) = 3 by rfl, neg_mul, one_mul, hv2, hv3]
    refine congrArg (2 * Real.exp (-b) * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 1 ∧ i.val ≠ 2 * 1 + 1) =
        {0, 1} := by decide
    rw [hf1, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1), hv0, hv1,
      show b + δ - b = δ by ring,
      show a - b * Real.cos v ^ 2 - (b + δ) * Real.sin v ^ 2 = a - (b + δ * Real.sin v ^ 2) by
        linear_combination -b * Real.cos_sq_add_sin_sq v,
      show a + δ - b * Real.cos v ^ 2 - (b + δ) * Real.sin v ^ 2 =
        a + δ - (b + δ * Real.sin v ^ 2) by
        linear_combination -b * Real.cos_sq_add_sin_sq v]
  have h_lim0 := tendsto_trig_pair_integral hd P₀ (by dsimp [P₀]; fun_prop)
    (fun v ↦ by simp [P₀]) fun δ hδ v ↦ by
      have hds : 0 ≤ δ * Real.sin v ^ 2 := mul_nonneg hδ.1.le (sq_nonneg _)
      have hds_le : δ * Real.sin v ^ 2 ≤ δ :=
        mul_le_of_le_one_right hδ.1.le (Real.sin_sq_le_one v)
      rw [mul_comm (b - a)]
      exact mul_le_mul (by linarith [hδ.2]) (by linarith) hd.le (by linarith [hδ.2])
  have h_lim1 := tendsto_trig_pair_integral hd P₁ (by dsimp [P₁]; fun_prop)
    (fun v ↦ by simp [P₁]; ring) fun δ hδ v ↦ by
      have hds : 0 ≤ δ * Real.sin v ^ 2 := mul_nonneg hδ.1.le (sq_nonneg _)
      have hds_le : δ * Real.sin v ^ 2 ≤ δ :=
        mul_le_of_le_one_right hδ.1.le (Real.sin_sq_le_one v)
      rw [show P₁ δ v = (b + δ * Real.sin v ^ 2 - a) * (b + δ * Real.sin v ^ 2 - (a + δ)) by
        dsimp [P₁]; ring]
      exact mul_le_mul (by linarith) (by linarith [hδ.2]) (by linarith [hδ.2]) (by linarith)
  have hL0 : Tendsto (fun δ : ℝ ↦ branchCutIntegral ![a, a + δ, b, b + δ] 0 1) (𝓝[>] 0)
      (𝓝 (Real.pi * Real.exp (-a) / (b - a))) :=
    Tendsto.congr' (EventuallyEq.symm h0_eq) (by
      rw [show Real.pi * Real.exp (-a) / (b - a) =
          2 * Real.exp (-a) * (Real.pi / 2 * (1 / (b - a))) by ring]
      exact h_lim0.const_mul _)
  have hL1 : Tendsto (fun δ : ℝ ↦ branchCutIntegral ![a, a + δ, b, b + δ] 1 1) (𝓝[>] 0)
      (𝓝 (Real.pi * Real.exp (-b) / (b - a))) :=
    Tendsto.congr' (EventuallyEq.symm h1_eq) (by
      rw [show Real.pi * Real.exp (-b) / (b - a) =
          2 * Real.exp (-b) * (Real.pi / 2 * (1 / (b - a))) by ring]
      exact h_lim1.const_mul _)
  have hid := (complexBingham_coalescence_fin_four hab).2.2.2.2.2
  rw [show Real.sqrt ((b - a) * (b - a)) = b - a by rw [← sq, Real.sqrt_sq hd.le],
    show Real.sqrt ((a - b) * (a - b)) = -(a - b) by
      rw [← sq, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hab)]] at hid
  rw [show complexBinghamConst (Matrix.diagonal fun i : Fin 2 ↦ (![a, b] i : ℂ)) =
      2 * Real.pi * (Real.pi * Real.exp (-a) / (b - a) - Real.pi * Real.exp (-b) / (b - a)) by
      rw [← hid]; ring]
  exact (hL0.sub hL1).const_mul _

/-- Concrete standing-hypothesis disproof of both printed expressions for Kent's formula
(`Univariate_integral_reduced.tex:1082`, `eqn:complex:Bingh`) at `k = 2` and `θ = ![1, 2]`:
- With 1-based index `r_TeX = r + 1`, the `(-1)^{r_TeX + 1} = (-1)^r` expression evaluates to
  `2 π² (exp (-1) + exp (-2)) ≠ 2 π² (exp (-1) - exp (-2))`.
- The reversed-denominator expression `2 π² ∑ exp (-θ_r) / ∏_{i ≠ r} (θ_r - θ_i)` evaluates to
  `2 π² (-exp (-1) + exp (-2)) < 0 < complexBinghamConst (diag θ)`. -/
theorem complexBingham_kent_printed_disproof :
    let θ : Fin 2 → ℝ := ![1, 2]
    (∀ i, 0 < θ i) ∧ Function.Injective θ ∧
      complexBinghamConst (Matrix.diagonal fun i ↦ (θ i : ℂ)) ≠
        2 * Real.pi ^ 2 *
          ∑ r : Fin 2, (-1 : ℝ) ^ ((r : ℕ) + 2) * Real.exp (-(θ r)) /
            ∏ i ∈ Finset.univ.erase r, (θ i - θ r) ∧
      complexBinghamConst (Matrix.diagonal fun i ↦ (θ i : ℂ)) ≠
        2 * Real.pi ^ 2 *
          ∑ r : Fin 2, Real.exp (-(θ r)) / ∏ i ∈ Finset.univ.erase r, (θ r - θ i) := by
  let θ : Fin 2 → ℝ := ![1, 2]
  have hθ : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hinj : Function.Injective θ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [θ] at hij
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have htrue : complexBinghamConst (Matrix.diagonal fun i ↦ (θ i : ℂ)) =
      2 * Real.pi ^ 2 * (Real.exp (-1) - Real.exp (-2)) := by
    rw [complexBingham_kent_formula θ hinj, Fintype.card_fin, Fin.sum_univ_two]
    simp only [he0, he1, Finset.prod_singleton, θ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hprint1 : 2 * Real.pi ^ 2 * ∑ r : Fin 2, (-1 : ℝ) ^ ((r : ℕ) + 2) * Real.exp (-(θ r)) /
        ∏ i ∈ Finset.univ.erase r, (θ i - θ r) =
      2 * Real.pi ^ 2 * (Real.exp (-1) + Real.exp (-2)) := by
    rw [Fin.sum_univ_two]; simp only [he0, he1, Finset.prod_singleton, Fin.val_zero, Fin.val_one,
      θ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hprint2 : 2 * Real.pi ^ 2 *
        ∑ r : Fin 2, Real.exp (-(θ r)) / ∏ i ∈ Finset.univ.erase r, (θ r - θ i) =
      2 * Real.pi ^ 2 * (-Real.exp (-1) + Real.exp (-2)) := by
    rw [Fin.sum_univ_two]
    simp only [he0, he1, Finset.prod_singleton, θ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  refine ⟨hθ, hinj, ?_, ?_⟩
  · rw [htrue, hprint1]; intro hEq
    have hdiff : 4 * Real.pi ^ 2 * Real.exp (-2) = 0 := by linarith
    exact absurd hdiff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
      (Real.exp_pos _).ne')
  · rw [htrue, hprint2]; intro hEq
    have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hexp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith

end CoalescenceAndDisproof

/-! ### 3. Section 5 Closed-Form Evaluation for `θ₂ = (5/6, 5/6, 5/3, 5/3, 5, 5)` -/

section SectionFiveWitness

private lemma theta2_pos : ∀ i : Fin 3, 0 < (![5 / 6, 5 / 3, 5] : Fin 3 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma theta2_inj : Function.Injective (![5 / 6, 5 / 3, 5] : Fin 3 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Closed-form probability density (`§5`, `Univariate_integral_reduced.tex:1398-1399`) for
`θ₂ = ![5 / 6, 5 / 3, 5]` with multiplicities `n = ![2, 2, 2]` and `γ = 0`. -/
theorem section_five_theta2_pdf_eq {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal ![5 / 6, 5 / 3, 5] ![2, 2, 2] 0 s =
      2 * Real.exp (-(5 / 6 * s)) - (5 / 2) * Real.exp (-(5 / 3 * s)) +
        (1 / 2) * Real.exp (-(5 * s)) := by
  rw [show (![2, 2, 2] : Fin 3 → ℕ) = fun _ ↦ 2 from by ext i; fin_cases i <;> rfl,
    chiSquaredLinCombPDFReal_exp_sum_eq theta2_pos theta2_inj hs, Fin.prod_univ_three,
    Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- Closed-form cumulative distribution function (`§5`) for `θ₂ = ![5 / 6, 5 / 3, 5]` with
multiplicities `n = ![2, 2, 2]` and `γ = 0` (`Univariate_integral_reduced.tex:1398-1399`). -/
theorem section_five_theta2_cdf_eq {x : ℝ} (hx : 0 < x) :
    (chiSquaredLinCombMeasure ![5 / 6, 5 / 3, 5] (fun _ ↦ (2 : ℝ)) 0 (Iic x)).toReal =
      1 - (12 / 5) * Real.exp (-(5 / 6 * x)) + (3 / 2) * Real.exp (-(5 / 3 * x)) -
        (1 / 10) * Real.exp (-(5 * x)) := by
  rw [chiSquaredLinCombMeasure_Iic_exp_sum_eq theta2_pos theta2_inj hx, Fin.prod_univ_three,
    Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

end SectionFiveWitness

end Papers.arxiv_2305_07434
