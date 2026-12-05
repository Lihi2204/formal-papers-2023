/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.MomentMatrix
public import Papers.arxiv_2310_08239.Section2AndBasis
public import Papers.arxiv_2310_08239.WeightFunctional

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor Product Orthogonal Polynomials and Bivariate Freud Weights

This module formalizes tensor products of univariate orthogonal polynomials on `I ×ˢ I` (including
`(a, b) × (a, b)`) and general/symmetric bivariate Freud weights on `ℝ²`, proving moment
factorization, diagonal Gram matrices, reflexivity, induced three-term relations with mutually
reverse coefficient matrices, sharp quartic coercivity (`0 < a`, `-2 * a < b`), positive
definiteness, central symmetry, and the even reflexive Freud MOPS three-term relations.

## Main declarations

* `tensorProductWeight`, `tensorRegion_isSymmetric`, `tensorProductWeight_isReflexive`,
  `tensorProductWeight_hasFiniteMoments`, `weightMomentFunctional_tensorProductWeight_monomialBiv`.
* `embedX`, `embedY`, `tensorPolySystem`, `tensorPolySystem_isReflexivePS`, `IsUnivariateOPS`,
  `univariateWeightFunctional`, `tensorMomentFunctional`, `tensorPolySystem_gramMatrix_diagonal`,
  `tensorPolySystem_isOPS`, `tensorPolySystem_isMOPS`, `tensorPolySystem_isOPS_weight`,
  `tensorPolySystem_isMOPS_weight`, `SatisfiesUnivariate3TR`,
  `tensorPolySystem_satisfiesGeneral3TR`, `tensorLambda1_isReverse_tensorLambda2`,
  `tensorGamma1_isReverse_tensorGamma2`, `tensorUpsilon1_isReverse_tensorUpsilon2`.
* `generalFreudPoly`, `generalFreudWeight`, `freudWeight`, `freudWeight_isReflexive`,
  `freudWeight_neg`, `freudWeight_hasFiniteMoments`, `freudFunctional`,
  `freudFunctional_isReflexive`, `freudFunctional_isPosDef`,
  `freudFunctional_isCentrallySymmetric`, `freud_any_mops_satisfies_even_reflexive_3TR`,
  `freud_mops_satisfies_even_reflexive_3TR`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 6.1
(lines 1155–1232) and 6.3 (lines 1326–1348).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix MatrixOrder
open MeasureTheory

/-! ### Part A: Tensor product of univariate orthogonal polynomials -/

/-- Tensor product bivariate weight function `W(x, y) = w(x) w(y)`. -/
def tensorProductWeight (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := w p.1 * w p.2

/-- Definitional expansion of `tensorProductWeight`. -/
theorem tensorProductWeight_def (w : ℝ → ℝ) :
    tensorProductWeight w = fun p : ℝ × ℝ ↦ w p.1 * w p.2 := by rfl

/-- Evaluation of `tensorProductWeight` at `p`. -/
@[simp] theorem tensorProductWeight_apply (w : ℝ → ℝ) (p : ℝ × ℝ) :
    tensorProductWeight w p = w p.1 * w p.2 := by rfl

/-- Any Cartesian square `I ×ˢ I ⊆ ℝ × ℝ` (e.g. `(a, b) × (a, b)`) is symmetric. -/
theorem tensorRegion_isSymmetric (I : Set ℝ) : IsSymmetricRegion (I ×ˢ I) :=
  (isSymmetricRegion_def _).mpr fun _ _ ↦ by simp [and_comm]

/-- `tensorProductWeight w` on `I ×ˢ I` (e.g. `Set.Ioo a b ×ˢ Set.Ioo a b`) is reflexive. -/
theorem tensorProductWeight_isReflexive (I : Set ℝ) (w : ℝ → ℝ) :
    IsReflexiveWeight (I ×ˢ I) (tensorProductWeight w) :=
  (isReflexiveWeight_def _ _).mpr ⟨tensorRegion_isSymmetric I, fun x y _ ↦ mul_comm (w x) (w y)⟩

/-- Finite univariate moments of `w` on `I` imply finite bivariate moments on `I ×ˢ I`. -/
theorem tensorProductWeight_hasFiniteMoments {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) :
    HasFiniteMoments (I ×ˢ I) (tensorProductWeight w) :=
  (hasFiniteMoments_def _ _).mpr fun m n ↦ by
    have hprod := (hw m).smul_prod (hw n)
    rw [Measure.prod_restrict I I, ← Measure.volume_eq_prod] at hprod
    exact hprod.congr (Filter.Eventually.of_forall fun p ↦ by simp [smul_eq_mul]; ring)

/-- Bivariate moments of `tensorProductWeight w` on `I ×ˢ I` factor into univariate moments. -/
theorem weightMomentFunctional_tensorProductWeight_monomialBiv {I : Set ℝ} {w : ℝ → ℝ}
    (hW2 : HasFiniteMoments (I ×ˢ I) (tensorProductWeight w)) (m n : ℕ) :
    weightMomentFunctional (I ×ˢ I) (tensorProductWeight w) hW2 (monomialBiv m n) =
      (∫ x in I, x ^ m * w x) * (∫ y in I, y ^ n * w y) := by
  rw [weightMomentFunctional_apply, show (fun p : ℝ × ℝ ↦
      MvPolynomial.eval ![p.1, p.2] (monomialBiv m n) * tensorProductWeight w p) =
    fun p : ℝ × ℝ ↦ (p.1 ^ m * w p.1) * (p.2 ^ n * w p.2) by ext p; simp; ring,
    Measure.volume_eq_prod]
  exact setIntegral_prod_mul (fun x : ℝ ↦ x ^ m * w x) (fun y : ℝ ↦ y ^ n * w y) I I

/-- Algebra embedding `p(x) ↦ p(varX)` of univariate polynomials into the first variable. -/
noncomputable def embedX : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := Polynomial.aeval varX

/-- Algebra embedding `q(y) ↦ q(varY)` of univariate polynomials into the second variable. -/
noncomputable def embedY : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := Polynomial.aeval varY

/-- Definitional expansion of `embedX`. -/
theorem embedX_def : embedX = Polynomial.aeval varX := by rfl

/-- Definitional expansion of `embedY`. -/
theorem embedY_def : embedY = Polynomial.aeval varY := by rfl

@[simp] private theorem embedX_C (r : ℝ) : embedX (Polynomial.C r) = MvPolynomial.C r := by
  simp [embedX]
@[simp] private theorem embedY_C (r : ℝ) : embedY (Polynomial.C r) = MvPolynomial.C r := by
  simp [embedY]
@[simp] private theorem embedX_X : embedX Polynomial.X = varX := by simp [embedX]
@[simp] private theorem embedY_X : embedY Polynomial.X = varY := by simp [embedY]

/-- Swapping variables transforms `embedX p` into `embedY p`. -/
@[simp] theorem swapVars_embedX (p : Polynomial ℝ) : swapVars (embedX p) = embedY p :=
  AlgHom.congr_fun (by ext; simp [embedX, embedY] : swapVars.toAlgHom.comp embedX = embedY) p

/-- Swapping variables transforms `embedY p` into `embedX p`. -/
@[simp] theorem swapVars_embedY (p : Polynomial ℝ) : swapVars (embedY p) = embedX p := by
  rw [← swapVars_embedX, swapVars_swapVars]

/-- Evaluating `embedX p` at `(x, y)` yields `p.eval x`. -/
@[simp] theorem eval_embedX (p : Polynomial ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (embedX p) = p.eval x := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  change _ = (Polynomial.evalRingHom x) _; rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Evaluating `embedY p` at `(x, y)` yields `p.eval y`. -/
@[simp] theorem eval_embedY (p : Polynomial ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (embedY p) = p.eval y := by
  rw [← swapVars_embedX, eval_swapVars, eval_embedX]

private theorem embedX_mul_embedY_eq_sum (p q : Polynomial ℝ) :
    embedX p * embedY q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      MvPolynomial.C (p.coeff i * q.coeff j) * monomialBiv i j := by
  have hp : embedX p = ∑ i ∈ p.support, MvPolynomial.C (p.coeff i) * varX ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hq : embedY q = ∑ j ∈ q.support, MvPolynomial.C (q.coeff j) * varY ^ j := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow q]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hp, hq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, monomialBiv_def]; ring

/-- Coefficient of `embedX p * embedY q` at `s` equals `p.coeff (s 0) * q.coeff (s 1)`. -/
theorem coeff_embedX_mul_embedY (p q : Polynomial ℝ) (s : Fin 2 →₀ ℕ) :
    (embedX p * embedY q).coeff s = p.coeff (s 0) * q.coeff (s 1) := by
  rw [embedX_mul_embedY_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_monomialBiv]
  by_cases hs : s 0 ∈ p.support ∧ s 1 ∈ q.support
  · refine (Finset.sum_eq_single (s 0) (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [show bivExp i j ≠ s from fun h ↦
        hi ((bivExp_injective (h.trans (bivExp_eta s).symm)).1)])
      fun h ↦ absurd hs.1 h).trans ?_
    refine (Finset.sum_eq_single (s 1) (fun j _ hj ↦ by
      simp [show bivExp (s 0) j ≠ s from fun h ↦
        hj ((bivExp_injective (h.trans (bivExp_eta s).symm)).2)])
      fun h ↦ absurd hs.2 h).trans (by simp [bivExp_eta])
  · have hzero : p.coeff (s 0) * q.coeff (s 1) = 0 := by
      by_cases h0 : s 0 ∈ p.support
      · rw [Polynomial.notMem_support_iff.mp (fun h1 ↦ hs ⟨h0, h1⟩), mul_zero]
      · rw [Polynomial.notMem_support_iff.mp h0, zero_mul]
    rw [hzero]; refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    simp [show bivExp i j ≠ s from fun heq ↦ by
      obtain ⟨rfl, rfl⟩ := bivExp_injective (heq.trans (bivExp_eta s).symm); exact hs ⟨hi, hj⟩]

/-- For nonzero `p, q`, `(embedX p * embedY q).totalDegree = p.natDegree + q.natDegree`. -/
theorem totalDegree_embedX_mul_embedY {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (embedX p * embedY q).totalDegree = p.natDegree + q.natDegree := by
  refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
  · rw [MvPolynomial.mem_support_iff, coeff_embedX_mul_embedY] at hs
    have ha := Polynomial.le_natDegree_of_ne_zero (left_ne_zero_of_mul hs)
    have hb := Polynomial.le_natDegree_of_ne_zero (right_ne_zero_of_mul hs)
    have hdeg := degree_eq_add_fin_two s; change s.degree ≤ p.natDegree + q.natDegree; omega
  · have hmem : bivExp p.natDegree q.natDegree ∈ (embedX p * embedY q).support := by
      rw [MvPolynomial.mem_support_iff, coeff_embedX_mul_embedY, bivExp_apply_zero,
        bivExp_apply_one]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
        (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hle : (bivExp p.natDegree q.natDegree).degree ≤ (embedX p * embedY q).totalDegree :=
      MvPolynomial.le_totalDegree hmem
    simpa only [degree_bivExp] using hle

/-- Tensor product bivariate polynomial system `ℙ_n = (p_{n-k}(x) p_k(y))_{0 ≤ k ≤ n}`. -/
noncomputable def tensorPolySystem (p : ℕ → Polynomial ℝ) (n : ℕ) (k : Fin (n + 1)) :
    MvPolynomial (Fin 2) ℝ := embedX (p (n - k.val)) * embedY (p k.val)

/-- Definitional expansion of `tensorPolySystem`. -/
theorem tensorPolySystem_def (p : ℕ → Polynomial ℝ) (n : ℕ) :
    tensorPolySystem p n = fun k : Fin (n + 1) ↦ embedX (p (n - k.val)) * embedY (p k.val) := by
  rfl

/-- Entrywise evaluation of `tensorPolySystem`. -/
@[simp] theorem tensorPolySystem_apply (p : ℕ → Polynomial ℝ) (n : ℕ) (k : Fin (n + 1)) :
    tensorPolySystem p n k = embedX (p (n - k.val)) * embedY (p k.val) := by rfl

/-- For any univariate polynomial sequence `p`, `tensorPolySystem p` is reflexive. -/
theorem tensorPolySystem_isReflexivePS (p : ℕ → Polynomial ℝ) :
    IsReflexivePS (tensorPolySystem p) :=
  (isReflexivePS_def _).mpr fun n ↦ (isReflexivePolyVec_iff_swapVars _).mpr fun k ↦ by
    simp only [tensorPolySystem_apply, map_mul, swapVars_embedX, swapVars_embedY, Fin.val_rev,
      Nat.succ_sub_succ_eq_sub]
    rw [show n - (n - k.val) = k.val by omega, mul_comm]

/-- Univariate orthogonal polynomial sequence `{p_n}_{n ≥ 0}` wrt `L : Polynomial ℝ →ₗ[ℝ] ℝ`. -/
def IsUnivariateOPS (L : Polynomial ℝ →ₗ[ℝ] ℝ) (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n : ℕ, (p n).natDegree = n) ∧ (∀ n : ℕ, 0 < L (p n * p n)) ∧
    (∀ m n : ℕ, m ≠ n → L (p m * p n) = 0)

/-- Definitional expansion of `IsUnivariateOPS`. -/
theorem isUnivariateOPS_def (L : Polynomial ℝ →ₗ[ℝ] ℝ) (p : ℕ → Polynomial ℝ) :
    IsUnivariateOPS L p ↔ (∀ n : ℕ, (p n).natDegree = n) ∧
      (∀ n : ℕ, 0 < L (p n * p n)) ∧ (∀ m n : ℕ, m ≠ n → L (p m * p n) = 0) := by rfl

/-- Every polynomial in a univariate OPS is nonzero. -/
theorem IsUnivariateOPS.ne_zero {L : Polynomial ℝ →ₗ[ℝ] ℝ} {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS L p) (n : ℕ) : p n ≠ 0 := by
  intro h0; have hpos := hp.2.1 n; rw [h0, zero_mul, map_zero] at hpos; exact lt_irrefl 0 hpos

private theorem integrableOn_eval_mul_uni {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) (f : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ f.eval x * w x) I volume := by
  have hsum : ∀ s : Finset ℕ,
      IntegrableOn (fun x ↦ ∑ i ∈ s, f.coeff i • (x ^ i * w x)) I volume := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a t, f.coeff i • (x ^ i * w x)) =
        (fun x ↦ f.coeff a • (x ^ a * w x) + ∑ i ∈ t, f.coeff i • (x ^ i * w x)) from
        funext fun _ ↦ Finset.sum_insert ha]
      exact ((hw a).smul (f.coeff a)).add ih
  refine (hsum f.support).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
  change _ = (Polynomial.evalRingHom x) _ * w x; rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- Univariate integral moment functional `f ↦ ∫ x in I, f(x) w(x) dx` (e.g. `I = Set.Ioo a b`). -/
noncomputable def univariateWeightFunctional (I : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun f := ∫ x in I, f.eval x * w x
  map_add' f g := by
    rw [show (fun x : ℝ ↦ (f + g).eval x * w x) =
      (fun x : ℝ ↦ f.eval x * w x) + (fun x : ℝ ↦ g.eval x * w x) by ext; simp [add_mul]]
    exact integral_add (integrableOn_eval_mul_uni hw f) (integrableOn_eval_mul_uni hw g)
  map_smul' c f := by
    rw [show (fun x : ℝ ↦ (c • f).eval x * w x) = fun x : ℝ ↦ c • (f.eval x * w x) by
      ext; simp [smul_eq_mul, mul_assoc], integral_smul, RingHom.id_apply]

/-- Evaluation of `univariateWeightFunctional` at `f`. -/
@[simp] theorem univariateWeightFunctional_apply (I : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) (f : Polynomial ℝ) :
    univariateWeightFunctional I w hw f = ∫ x in I, f.eval x * w x := by rfl

private theorem sum_support_tensor_eq_of_subset (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (H : MvPolynomial (Fin 2) ℝ) {S : Finset (Fin 2 →₀ ℕ)} (hHS : H.support ⊆ S) :
    (∑ s ∈ H.support, H.coeff s * (L (Polynomial.X ^ (s 0)) * L (Polynomial.X ^ (s 1)))) =
      ∑ s ∈ S, H.coeff s * (L (Polynomial.X ^ (s 0)) * L (Polynomial.X ^ (s 1))) :=
  Finset.sum_subset hHS fun s _ hs ↦ by rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]

/-- Tensor bivariate moment functional `L ⊗ L` sending `x^a y^b` to `L(X^a) L(X^b)`. -/
noncomputable def tensorMomentFunctional (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun F := ∑ s ∈ F.support, F.coeff s * (L (Polynomial.X ^ (s 0)) * L (Polynomial.X ^ (s 1)))
  map_add' F G := by
    classical
    rw [sum_support_tensor_eq_of_subset L (F + G) MvPolynomial.support_add,
      sum_support_tensor_eq_of_subset L F Finset.subset_union_left,
      sum_support_tensor_eq_of_subset L G Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c F := by
    classical
    rw [RingHom.id_apply, smul_eq_mul,
      sum_support_tensor_eq_of_subset L (c • F) MvPolynomial.support_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Action of `tensorMomentFunctional L` on `monomialBiv a b`. -/
@[simp] theorem tensorMomentFunctional_monomialBiv (L : Polynomial ℝ →ₗ[ℝ] ℝ) (a b : ℕ) :
    tensorMomentFunctional L (monomialBiv a b) = L (Polynomial.X ^ a) * L (Polynomial.X ^ b) := by
  change ∑ s ∈ (monomialBiv a b).support,
      (monomialBiv a b).coeff s * (L (Polynomial.X ^ (s 0)) * L (Polynomial.X ^ (s 1))) = _
  refine (Finset.sum_eq_single (bivExp a b) (fun s _ hs ↦ by simp [coeff_monomialBiv, Ne.symm hs])
    fun hnot ↦ absurd ?_ hnot).trans (by simp [coeff_monomialBiv])
  rw [MvPolynomial.mem_support_iff, coeff_monomialBiv]; simp

/-- `tensorMomentFunctional L` factors on pure tensors: `(L ⊗ L)(f(x) g(y)) = L(f) L(g)`. -/
@[simp] theorem tensorMomentFunctional_embedX_mul_embedY (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (f g : Polynomial ℝ) : tensorMomentFunctional L (embedX f * embedY g) = L f * L g := by
  have hL : ∀ q : Polynomial ℝ, L q = ∑ i ∈ q.support, q.coeff i * L (Polynomial.X ^ i) :=
    fun q ↦ by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow q]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.C_mul', map_smul]; rfl
  rw [embedX_mul_embedY_eq_sum, map_sum, hL f, hL g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.C_mul', map_smul, tensorMomentFunctional_monomialBiv, smul_eq_mul]; ring

/-- `tensorMomentFunctional L` is always a reflexive bivariate moment functional. -/
theorem tensorMomentFunctional_isReflexive (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    IsReflexiveFunctional (tensorMomentFunctional L) :=
  (isReflexiveFunctional_def _).mpr fun _ _ ↦ by simp [mul_comm]

/-- Agreement of `tensorMomentFunctional (univariateWeightFunctional I w hw)` with
`weightMomentFunctional (I ×ˢ I) (tensorProductWeight w) _` (e.g. for `I = Set.Ioo a b`). -/
theorem tensorMomentFunctional_univariateWeightFunctional {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) :
    tensorMomentFunctional (univariateWeightFunctional I w hw) =
      weightMomentFunctional (I ×ˢ I) (tensorProductWeight w)
        (tensorProductWeight_hasFiniteMoments hw) := by
  apply LinearMap.ext; intro F
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv F]
  conv_rhs => rw [mvPolynomial_eq_sum_monomialBiv F]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.C_mul', map_smul, map_smul, tensorMomentFunctional_monomialBiv,
    weightMomentFunctional_tensorProductWeight_monomialBiv]; simp

/-- Entrywise Gram matrix formula for `tensorPolySystem p` under `tensorMomentFunctional L`. -/
theorem gramMatrix_tensorPolySystem_apply (L : Polynomial ℝ →ₗ[ℝ] ℝ) (p : ℕ → Polynomial ℝ)
    (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    gramMatrix (tensorMomentFunctional L) (tensorPolySystem p) m n i j =
      L (p (m - i.val) * p (n - j.val)) * L (p i.val * p j.val) := by
  rw [gramMatrix_apply, tensorPolySystem_apply, tensorPolySystem_apply]
  have hmul : (embedX (p (m - i.val)) * embedY (p i.val)) *
      (embedX (p (n - j.val)) * embedY (p j.val)) =
      embedX (p (m - i.val) * p (n - j.val)) * embedY (p i.val * p j.val) := by
    simp only [map_mul]; ring
  rw [hmul, tensorMomentFunctional_embedX_mul_embedY]

/-- For a univariate OPS `p`, the degree-`n` Gram matrix of `tensorPolySystem p` is diagonal. -/
theorem tensorPolySystem_gramMatrix_diagonal {L : Polynomial ℝ →ₗ[ℝ] ℝ} {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS L p) (n : ℕ) :
    gramMatrix (tensorMomentFunctional L) (tensorPolySystem p) n n =
      Matrix.diagonal (fun k : Fin (n + 1) ↦
        L (p (n - k.val) * p (n - k.val)) * L (p k.val * p k.val)) := by
  ext i j; rw [gramMatrix_tensorPolySystem_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij, hp.2.2 i.val j.val (Fin.val_ne_of_ne hij), mul_zero]

/-- If `p` is a univariate OPS wrt `L`, `tensorPolySystem p` is a bivariate OPS wrt `L ⊗ L`. -/
theorem tensorPolySystem_isOPS {L : Polynomial ℝ →ₗ[ℝ] ℝ} {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS L p) : IsOPS (tensorMomentFunctional L) (tensorPolySystem p) := by
  have hpos : ∀ n : ℕ,
      (gramMatrix (tensorMomentFunctional L) (tensorPolySystem p) n n).PosDef := fun n ↦ by
    rw [tensorPolySystem_gramMatrix_diagonal hp n, Matrix.posDef_diagonal_iff]
    exact fun k ↦ mul_pos (hp.2.1 (n - k.val)) (hp.2.1 k.val)
  rw [isOPS_def]; refine ⟨(isPolynomialSystem_def _).mpr ⟨fun n k ↦ ?_, fun n ↦ ?_⟩, hpos, ?_⟩
  · rw [tensorPolySystem_apply,
      totalDegree_embedX_mul_embedY (hp.ne_zero (n - k.val)) (hp.ne_zero k.val),
      hp.1 (n - k.val), hp.1 k.val]; omega
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hquad : star c ⬝ᵥ
        (gramMatrix (tensorMomentFunctional L) (tensorPolySystem p) n n *ᵥ c) = 0 := by
      have h0 : tensorMomentFunctional L ((∑ a, c a • tensorPolySystem p n a) *
          (∑ b, c b • tensorPolySystem p n b)) = 0 := by rw [hc, zero_mul, map_zero]
      rw [← h0]
      simp only [star_trivial, dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_comm (tensorPolySystem p n b)]; ring
    exact congrFun (by by_contra hne; exact ne_of_gt ((hpos n).dotProduct_mulVec_pos hne) hquad) i
  · intro m n hmn; ext i j; rw [gramMatrix_tensorPolySystem_apply, Matrix.zero_apply]
    by_cases hij : i.val = j.val
    · rw [hp.2.2 _ _ (by omega : m - i.val ≠ n - j.val), zero_mul]
    · rw [hp.2.2 _ _ hij, mul_zero]

/-- If `p` is a monic univariate OPS wrt `L`, `tensorPolySystem p` is a bivariate MOPS. -/
theorem tensorPolySystem_isMOPS {L : Polynomial ℝ →ₗ[ℝ] ℝ} {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS L p) (hmon : ∀ n : ℕ, (p n).Monic) :
    IsMOPS (tensorMomentFunctional L) (tensorPolySystem p) := by
  have hops := tensorPolySystem_isOPS hp
  have hlead : ∀ d : ℕ, (p d).coeff d = 1 := fun d ↦ by
    have h := (hmon d).leadingCoeff; rwa [Polynomial.leadingCoeff, hp.1 d] at h
  rw [isMOPS_def]; refine ⟨hops, (isMonicPS_def _).mpr fun n k ↦ ?_⟩
  have hdeg := ((isPolynomialSystem_def _).mp ((isOPS_def _ _).mp hops).1).1 n k
  rw [isMonicBivPoly_def]; refine ⟨hdeg.le, fun s hs ↦ ?_⟩
  rw [tensorPolySystem_apply, coeff_embedX_mul_embedY, canonicalBasisVec_apply, coeff_monomialBiv]
  have hsum := degree_eq_add_fin_two s
  by_cases hs1 : s 1 = k.val
  · have hs0 : s 0 = n - k.val := by omega
    have heq : bivExp (n - k.val) k.val = s := by rw [← hs0, ← hs1, bivExp_eta]
    rw [hs0, hs1, ite_eq_left_iff.mpr fun h ↦ absurd heq h, hlead, hlead, mul_one]
  · have hne : bivExp (n - k.val) k.val ≠ s := fun heq ↦
      hs1 ((bivExp_injective (heq.trans (bivExp_eta s).symm)).2.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p (n - k.val)) (by rw [hp.1]; omega),
        zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p k.val) (by rw [hp.1]; omega), mul_zero]

/-- Weight-function form: if `p` is a univariate OPS wrt `univariateWeightFunctional I w hw`,
then `tensorPolySystem p` is a bivariate OPS wrt `weightMomentFunctional (I ×ˢ I) (w ⊗ w)`. -/
theorem tensorPolySystem_isOPS_weight {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS (univariateWeightFunctional I w hw) p) :
    IsOPS (weightMomentFunctional (I ×ˢ I) (tensorProductWeight w)
      (tensorProductWeight_hasFiniteMoments hw)) (tensorPolySystem p) := by
  rw [← tensorMomentFunctional_univariateWeightFunctional hw]; exact tensorPolySystem_isOPS hp

/-- Weight-function form: if `p` is a monic univariate OPS wrt `univariateWeightFunctional I w hw`,
then `tensorPolySystem p` is a bivariate MOPS wrt `weightMomentFunctional (I ×ˢ I) (w ⊗ w)`. -/
theorem tensorPolySystem_isMOPS_weight {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m * w x) I volume) {p : ℕ → Polynomial ℝ}
    (hp : IsUnivariateOPS (univariateWeightFunctional I w hw) p) (hmon : ∀ n : ℕ, (p n).Monic) :
    IsMOPS (weightMomentFunctional (I ×ˢ I) (tensorProductWeight w)
      (tensorProductWeight_hasFiniteMoments hw)) (tensorPolySystem p) := by
  rw [← tensorMomentFunctional_univariateWeightFunctional hw]; exact tensorPolySystem_isMOPS hp hmon

/-- Univariate 3TR `X * p_n = λ_n p_{n+1} + γ_n p_n + υ_n p_{n-1}` for `n ≥ 0` (`p_{-1} = 0`). -/
def SatisfiesUnivariate3TR (p : ℕ → Polynomial ℝ) (lam gam ups : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, Polynomial.X * p n = Polynomial.C (lam n) * p (n + 1) +
    Polynomial.C (gam n) * p n + Polynomial.C (ups n) * (match n with | 0 => 0 | m + 1 => p m)

/-- Definitional expansion of `SatisfiesUnivariate3TR`. -/
theorem satisfiesUnivariate3TR_def (p : ℕ → Polynomial ℝ) (lam gam ups : ℕ → ℝ) :
    SatisfiesUnivariate3TR p lam gam ups ↔ ∀ n : ℕ, Polynomial.X * p n =
      Polynomial.C (lam n) * p (n + 1) + Polynomial.C (gam n) * p n +
        Polynomial.C (ups n) * (match n with | 0 => 0 | m + 1 => p m) := by rfl

/-- First leading recurrence matrix `Λ_{n,1}` of size `(n + 1) × (n + 2)`. -/
def tensorLambda1 (lam : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = i.castSucc then lam (n - i.val) else 0

/-- Second leading recurrence matrix `Λ_{n,2}` of size `(n + 1) × (n + 2)`. -/
def tensorLambda2 (lam : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = i.succ then lam i.val else 0

/-- First middle recurrence matrix `Γ_{n,1} = diag(γ_n, γ_{n-1}, …, γ_0)`. -/
def tensorGamma1 (gam : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun i ↦ gam (n - i.val)

/-- Second middle recurrence matrix `Γ_{n,2} = diag(γ_0, γ_1, …, γ_n)`. -/
def tensorGamma2 (gam : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun i ↦ gam i.val

/-- First trailing recurrence matrix `Υ_{n,1}` of size `(n + 1) × n`. -/
def tensorUpsilon1 (ups : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then ups (n - i.val) else 0

/-- Second trailing recurrence matrix `Υ_{n,2}` of size `(n + 1) × n`. -/
def tensorUpsilon2 (ups : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j.succ then ups i.val else 0

/-- Entrywise evaluation of `tensorLambda1`. -/
@[simp] theorem tensorLambda1_apply (lam : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    tensorLambda1 lam n i j = if j = i.castSucc then lam (n - i.val) else 0 := by rfl

/-- Entrywise evaluation of `tensorLambda2`. -/
@[simp] theorem tensorLambda2_apply (lam : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    tensorLambda2 lam n i j = if j = i.succ then lam i.val else 0 := by rfl

/-- Definitional expansion of `tensorGamma1`. -/
theorem tensorGamma1_def (gam : ℕ → ℝ) (n : ℕ) :
    tensorGamma1 gam n = Matrix.diagonal fun i ↦ gam (n - i.val) := by rfl

/-- Definitional expansion of `tensorGamma2`. -/
theorem tensorGamma2_def (gam : ℕ → ℝ) (n : ℕ) :
    tensorGamma2 gam n = Matrix.diagonal fun i ↦ gam i.val := by rfl

/-- Entrywise evaluation of `tensorUpsilon1`. -/
@[simp] theorem tensorUpsilon1_apply (ups : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    tensorUpsilon1 ups n i j = if i.val = j.val then ups (n - i.val) else 0 := by rfl

/-- Entrywise evaluation of `tensorUpsilon2`. -/
@[simp] theorem tensorUpsilon2_apply (ups : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    tensorUpsilon2 ups n i j = if i = j.succ then ups i.val else 0 := by rfl

private theorem map_C_mulVec_single {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : Fin c → MvPolynomial (Fin 2) ℝ) (i : Fin r) (j₀ : Fin c) (h0 : ∀ j ≠ j₀, M i j = 0) :
    (M.map MvPolynomial.C *ᵥ v) i = MvPolynomial.C (M i j₀) * v j₀ :=
  Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [h0 j hj]) fun h ↦ absurd (Finset.mem_univ _) h

/-- A univariate 3TR induces the bivariate 3TR on `tensorPolySystem p`. -/
theorem tensorPolySystem_satisfiesGeneral3TR {p : ℕ → Polynomial ℝ} {lam gam ups : ℕ → ℝ}
    (h3 : SatisfiesUnivariate3TR p lam gam ups) :
    SatisfiesGeneral3TR (tensorPolySystem p) (tensorLambda1 lam) (tensorLambda2 lam)
      (tensorGamma1 gam) (tensorGamma2 gam) (tensorUpsilon1 ups) (tensorUpsilon2 ups) := by
  rw [satisfiesGeneral3TR_def]
  have h3' := (satisfiesUnivariate3TR_def p lam gam ups).mp h3
  intro n; constructor <;> funext i
  · rw [show varX * tensorPolySystem p n i =
      embedX (Polynomial.X * p (n - i.val)) * embedY (p i.val) by
        rw [tensorPolySystem_apply, map_mul, embedX_X, mul_assoc], h3' (n - i.val)]
    simp only [Pi.add_apply, map_add, map_mul, embedX_C, add_mul]
    rw [map_C_mulVec_single (tensorLambda1 lam n) _ i i.castSucc
        fun j hj ↦ by simp [tensorLambda1_apply, hj],
      map_C_mulVec_single (tensorGamma1 gam n) _ i i
        fun j hj ↦ by simp [tensorGamma1_def, Matrix.diagonal_apply_ne _ hj.symm]]
    simp only [tensorLambda1_apply, ↓reduceIte, tensorGamma1_def, Matrix.diagonal_apply_eq,
      tensorPolySystem_apply, Fin.val_castSucc]
    rw [show n + 1 - i.val = n - i.val + 1 by omega]
    have ht3 : ((tensorUpsilon1 ups n).map MvPolynomial.C *ᵥ prevVec (tensorPolySystem p) n) i =
        MvPolynomial.C (ups (n - i.val)) *
          embedX (match n - i.val with | 0 => 0 | m + 1 => p m) * embedY (p i.val) := by
      cases n with
      | zero => rw [Nat.zero_sub]; simp [Matrix.mulVec, dotProduct]
      | succ m =>
        rw [prevVec_succ]
        by_cases hilt : i.val < m + 1
        · rw [map_C_mulVec_single (tensorUpsilon1 ups (m + 1)) _ i ⟨i.val, hilt⟩ fun j hj ↦ by
            simp [tensorUpsilon1_apply, show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]]
          simp only [tensorUpsilon1_apply, tensorPolySystem_apply, ↓reduceIte]
          rw [show m + 1 - i.val = (m - i.val) + 1 by omega, mul_assoc]
        · change ∑ j, MvPolynomial.C (tensorUpsilon1 ups (m + 1) i j) * tensorPolySystem p m j = _
          rw [Finset.sum_eq_zero fun j _ ↦ by
            simp [tensorUpsilon1_apply, show i.val ≠ j.val by omega]]
          rw [show i.val = m + 1 by omega, Nat.sub_self]; simp
    rw [ht3]; cases n - i.val <;> ring
  · rw [show varY * tensorPolySystem p n i =
      embedX (p (n - i.val)) * embedY (Polynomial.X * p i.val) by
        rw [tensorPolySystem_apply, map_mul, embedY_X]; ring, h3' i.val]
    simp only [Pi.add_apply, map_add, map_mul, embedY_C, mul_add]
    rw [map_C_mulVec_single (tensorLambda2 lam n) _ i i.succ
        fun j hj ↦ by simp [tensorLambda2_apply, hj],
      map_C_mulVec_single (tensorGamma2 gam n) _ i i
        fun j hj ↦ by simp [tensorGamma2_def, Matrix.diagonal_apply_ne _ hj.symm]]
    simp only [tensorLambda2_apply, ↓reduceIte, tensorGamma2_def, Matrix.diagonal_apply_eq,
      tensorPolySystem_apply, Fin.val_succ]
    rw [show n + 1 - (i.val + 1) = n - i.val by omega]
    have ht3 : ((tensorUpsilon2 ups n).map MvPolynomial.C *ᵥ prevVec (tensorPolySystem p) n) i =
        embedX (p (n - i.val)) *
          (MvPolynomial.C (ups i.val) * embedY (match i.val with | 0 => 0 | m + 1 => p m)) := by
      cases n with
      | zero => rw [show i.val = 0 by omega]; simp [Matrix.mulVec, dotProduct]
      | succ m =>
        rw [prevVec_succ]; refine Fin.cases ?_ (fun j₀ ↦ ?_) i
        · change ∑ j, MvPolynomial.C (tensorUpsilon2 ups (m + 1) 0 j) * tensorPolySystem p m j = _
          rw [Finset.sum_eq_zero fun j _ ↦ by
            simp [tensorUpsilon2_apply, (Fin.succ_ne_zero j).symm]]; simp
        · rw [map_C_mulVec_single (tensorUpsilon2 ups (m + 1)) _ j₀.succ j₀
            fun j hj ↦ by simp [tensorUpsilon2_apply, Fin.succ_inj, hj.symm]]
          simp only [tensorUpsilon2_apply, ↓reduceIte, tensorPolySystem_apply, Fin.val_succ]
          rw [show m + 1 - (j₀.val + 1) = m - j₀.val by omega]; ring
    rw [ht3]; cases i.val <;> ring

/-- `Λ_{n,1}` and `Λ_{n,2}` are mutual reverse matrices: `Λ_{n,1} ⇋ Λ_{n,2}`. -/
theorem tensorLambda1_isReverse_tensorLambda2 (lam : ℕ → ℝ) (n : ℕ) :
    (tensorLambda1 lam n).IsReverse (tensorLambda2 lam n) := by
  rw [Matrix.isReverse_def]
  ext i j
  simp only [Matrix.rectReverse_apply, tensorLambda1_apply, tensorLambda2_apply, Fin.val_rev,
    Nat.succ_sub_succ_eq_sub]
  have hiff : j.rev = i.rev.castSucc ↔ j = i.succ := by
    constructor <;> intro h <;> ext <;> have hv := congrArg Fin.val h <;>
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at hv ⊢ <;> omega
  rw [show n - (n - i.val) = i.val by omega]; simp only [hiff]

/-- `Γ_{n,1}` and `Γ_{n,2}` are mutual reverse matrices: `Γ_{n,1} ⇋ Γ_{n,2}`. -/
theorem tensorGamma1_isReverse_tensorGamma2 (gam : ℕ → ℝ) (n : ℕ) :
    (tensorGamma1 gam n).IsReverse (tensorGamma2 gam n) := by
  rw [Matrix.isReverse_def, tensorGamma1_def, tensorGamma2_def, Matrix.rectReverse_diagonal]
  congr 1; ext i; simp only [Function.comp_apply, Fin.val_rev]; congr 1; omega

/-- `Υ_{n,1}` and `Υ_{n,2}` are mutual reverse matrices: `Υ_{n,1} ⇋ Υ_{n,2}`. -/
theorem tensorUpsilon1_isReverse_tensorUpsilon2 (ups : ℕ → ℝ) (n : ℕ) :
    (tensorUpsilon1 ups n).IsReverse (tensorUpsilon2 ups n) := by
  rw [Matrix.isReverse_def]
  ext i j
  simp only [Matrix.rectReverse_apply, tensorUpsilon1_apply, tensorUpsilon2_apply, Fin.val_rev,
    Nat.succ_sub_succ_eq_sub]
  have hiff : n - i.val = n - (j.val + 1) ↔ i = j.succ :=
    ⟨fun h ↦ Fin.ext (by simp only [Fin.val_succ]; omega),
      fun h ↦ by have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega⟩
  rw [show n - (n - i.val) = i.val by omega]; simp only [hiff]

/-! ### Part B: Bivariate Freud weight function -/

/-- General bivariate quartic Freud exponent polynomial `q(x, y)`. -/
def generalFreudPoly (a40 a22 a04 a20 a02 : ℝ) (p : ℝ × ℝ) : ℝ :=
  a40 * p.1 ^ 4 + a22 * p.1 ^ 2 * p.2 ^ 2 + a04 * p.2 ^ 4 + a20 * p.1 ^ 2 + a02 * p.2 ^ 2

/-- Definitional expansion of `generalFreudPoly`. -/
theorem generalFreudPoly_def (a40 a22 a04 a20 a02 : ℝ) :
    generalFreudPoly a40 a22 a04 a20 a02 = fun p : ℝ × ℝ ↦
      a40 * p.1 ^ 4 + a22 * p.1 ^ 2 * p.2 ^ 2 + a04 * p.2 ^ 4 +
        a20 * p.1 ^ 2 + a02 * p.2 ^ 2 := by rfl

/-- Evaluation of `generalFreudPoly` at `p`. -/
@[simp] theorem generalFreudPoly_apply (a40 a22 a04 a20 a02 : ℝ) (p : ℝ × ℝ) :
    generalFreudPoly a40 a22 a04 a20 a02 p = a40 * p.1 ^ 4 + a22 * p.1 ^ 2 * p.2 ^ 2 +
      a04 * p.2 ^ 4 + a20 * p.1 ^ 2 + a02 * p.2 ^ 2 := by rfl

/-- General bivariate Freud weight function `W(x, y) = e^{-q(x, y)}` on `ℝ²`. -/
noncomputable def generalFreudWeight (a40 a22 a04 a20 a02 : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-generalFreudPoly a40 a22 a04 a20 a02 p)

/-- Definitional expansion of `generalFreudWeight`. -/
theorem generalFreudWeight_def (a40 a22 a04 a20 a02 : ℝ) :
    generalFreudWeight a40 a22 a04 a20 a02 =
      fun p : ℝ × ℝ ↦ Real.exp (-generalFreudPoly a40 a22 a04 a20 a02 p) := by rfl

/-- Evaluation of `generalFreudWeight` at `p`. -/
@[simp] theorem generalFreudWeight_apply (a40 a22 a04 a20 a02 : ℝ) (p : ℝ × ℝ) :
    generalFreudWeight a40 a22 a04 a20 a02 p =
      Real.exp (-generalFreudPoly a40 a22 a04 a20 a02 p) := by rfl

/-- Symmetric bivariate Freud weight `W(x, y) = e^{-[a(x^4 + y^4) + b x^2 y^2 + c(x^2 + y^2)]}`. -/
noncomputable def freudWeight (a b c : ℝ) : ℝ × ℝ → ℝ := generalFreudWeight a b a c c

/-- Definitional expansion of `freudWeight`. -/
theorem freudWeight_def (a b c : ℝ) : freudWeight a b c = generalFreudWeight a b a c c := by rfl

/-- Explicit exponent formula for `freudWeight`. -/
@[simp] theorem freudWeight_apply (a b c : ℝ) (p : ℝ × ℝ) :
    freudWeight a b c p =
      Real.exp (-(a * (p.1 ^ 4 + p.2 ^ 4) + b * p.1 ^ 2 * p.2 ^ 2 + c * (p.1 ^ 2 + p.2 ^ 2))) := by
  simp only [freudWeight, generalFreudWeight_apply, generalFreudPoly_apply]; congr 1; ring

/-- `freudWeight a b c` is strictly positive everywhere on `ℝ²`. -/
theorem freudWeight_pos (a b c : ℝ) (p : ℝ × ℝ) : 0 < freudWeight a b c p := Real.exp_pos _

/-- `freudWeight a b c` is a reflexive weight function on `ℝ²`. -/
theorem freudWeight_isReflexive (a b c : ℝ) :
    IsReflexiveWeight Set.univ (freudWeight a b c) := by
  rw [isReflexiveWeight_def, isSymmetricRegion_def]
  refine ⟨fun _ _ ↦ by simp, fun x y _ ↦ ?_⟩; simp only [freudWeight_apply]; congr 1; ring

/-- `freudWeight a b c` is an even function on `ℝ²`: `W(-x, -y) = W(x, y)`. -/
theorem freudWeight_neg (a b c : ℝ) (p : ℝ × ℝ) :
    freudWeight a b c (-p) = freudWeight a b c p := by
  simp only [freudWeight_apply, Prod.fst_neg, Prod.snd_neg]; congr 1; ring

private theorem quartic_coercive_bound (a b x y : ℝ) :
    min a ((2 * a + b) / 2) * (x ^ 4 + y ^ 4) ≤ a * (x ^ 4 + y ^ 4) + b * x ^ 2 * y ^ 2 := by
  have h1 : min a ((2 * a + b) / 2) ≤ a := min_le_left _ _
  have h2 : min a ((2 * a + b) / 2) ≤ (2 * a + b) / 2 := min_le_right _ _
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hy4 : 0 ≤ y ^ 4 := by positivity
  by_cases hb0 : 0 ≤ b
  · have hxy : 0 ≤ b * x ^ 2 * y ^ 2 := by positivity
    nlinarith
  · push Not at hb0
    have hsq : 0 ≤ (-b / 2) * (x ^ 2 - y ^ 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith

private theorem quartic_quad_lower_bound {δ : ℝ} (hδ : 0 < δ) (c t : ℝ) :
    (δ / 2) * t ^ 2 - (2 * c - δ) ^ 2 / (16 * δ) ≤ δ * t ^ 4 + c * t ^ 2 := by
  have h16 : 0 < 16 * δ := by positivity
  have hsq : 0 ≤ (4 * δ * t ^ 2 + (2 * c - δ)) ^ 2 := sq_nonneg _
  have hid : 16 * δ * ((δ * t ^ 4 + c * t ^ 2) -
        ((δ / 2) * t ^ 2 - (2 * c - δ) ^ 2 / (16 * δ))) =
      (4 * δ * t ^ 2 + (2 * c - δ)) ^ 2 := by field_simp [hδ.ne']; ring
  nlinarith

private theorem integrable_abs_pow_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ m * Real.exp (-α * x ^ 2)) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq hα
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ))).norm.congr
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos (-α * x ^ 2))])

/-- Under the sharp quartic coercivity conditions `0 < a` and `-2 * a < b`, `freudWeight a b c`
has finite moments of all orders on `ℝ²`. -/
theorem freudWeight_hasFiniteMoments {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    HasFiniteMoments Set.univ (freudWeight a b c) := by
  rw [hasFiniteMoments_def]; intro m n; rw [integrableOn_univ]
  let δ := min a ((2 * a + b) / 2)
  have hδ : 0 < δ := lt_min ha (by linarith)
  let K := (2 * c - δ) ^ 2 / (16 * δ)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (Real.exp (2 * K) * (|p.1| ^ m * Real.exp (-(δ / 2) * p.1 ^ 2))) •
        (|p.2| ^ n * Real.exp (-(δ / 2) * p.2 ^ 2))) volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_abs_pow_mul_exp_neg_mul_sq (by positivity) m).const_mul _).smul_prod
      (integrable_abs_pow_mul_exp_neg_mul_sq (by positivity) n)
  refine hdom.mono' (by simp only [freudWeight_apply]; fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hq1 : δ * (p.1 ^ 4 + p.2 ^ 4) ≤ a * (p.1 ^ 4 + p.2 ^ 4) + b * p.1 ^ 2 * p.2 ^ 2 :=
    quartic_coercive_bound a b p.1 p.2
  have hq2 := quartic_quad_lower_bound hδ c p.1
  have hq3 := quartic_quad_lower_bound hδ c p.2
  have hw_le : freudWeight a b c p ≤
      Real.exp (2 * K) * Real.exp (-(δ / 2) * p.1 ^ 2) * Real.exp (-(δ / 2) * p.2 ^ 2) := by
    rw [freudWeight_apply, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [K] at hq2 hq3 ⊢; linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos (freudWeight_pos a b c p), smul_eq_mul]
  calc |p.1| ^ m * |p.2| ^ n * freudWeight a b c p
      ≤ |p.1| ^ m * |p.2| ^ n * (Real.exp (2 * K) * Real.exp (-(δ / 2) * p.1 ^ 2) *
          Real.exp (-(δ / 2) * p.2 ^ 2)) := mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ = (Real.exp (2 * K) * (|p.1| ^ m * Real.exp (-(δ / 2) * p.1 ^ 2))) *
          (|p.2| ^ n * Real.exp (-(δ / 2) * p.2 ^ 2)) := by ring

/-- Bivariate Freud moment functional on `MvPolynomial (Fin 2) ℝ` for `0 < a` and `-2 * a < b`. -/
noncomputable def freudFunctional {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  weightMomentFunctional Set.univ (freudWeight a b c) (freudWeight_hasFiniteMoments ha hb c)

/-- Definitional expansion of `freudFunctional`. -/
theorem freudFunctional_def {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    freudFunctional ha hb c = weightMomentFunctional Set.univ (freudWeight a b c)
      (freudWeight_hasFiniteMoments ha hb c) := by rfl

/-- Evaluation of `freudFunctional` as an integral over `ℝ²`. -/
@[simp] theorem freudFunctional_apply {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ)
    (f : MvPolynomial (Fin 2) ℝ) : freudFunctional ha hb c f =
      ∫ p : ℝ × ℝ, MvPolynomial.eval ![p.1, p.2] f * freudWeight a b c p := by
  rw [freudFunctional_def, weightMomentFunctional_apply, MeasureTheory.setIntegral_univ]

/-- `freudFunctional` is a reflexive moment functional. -/
theorem freudFunctional_isReflexive {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    IsReflexiveFunctional (freudFunctional ha hb c) :=
  weightMomentFunctional_isReflexive MeasurableSet.univ
    (freudWeight_hasFiniteMoments ha hb c) (freudWeight_isReflexive a b c)

/-- `freudFunctional` is positive definite. -/
theorem freudFunctional_isPosDef {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    IsPosDefFunctional (freudFunctional ha hb c) :=
  weightMomentFunctional_isPosDef_of_open MeasurableSet.univ isOpen_univ Set.univ_nonempty
    Set.Subset.rfl (freudWeight_hasFiniteMoments ha hb c)
    (fun p _ ↦ (freudWeight_pos a b c p).le) (fun p _ ↦ freudWeight_pos a b c p)

private theorem integral_real_eq_zero_of_odd {g : ℝ → ℝ} (hg : ∀ t : ℝ, g (-t) = -g t) :
    (∫ t : ℝ, g t) = 0 := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  have h2 : (∫ t : ℝ, g (-t)) = -∫ t : ℝ, g t := by simp_rw [hg, integral_neg]
  linarith

/-- `freudFunctional` is centrally symmetric because `freudWeight a b c` is even on `ℝ²`. -/
theorem freudFunctional_isCentrallySymmetric {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b) (c : ℝ) :
    IsCentrallySymmetricFunctional (freudFunctional ha hb c) := by
  rw [isCentrallySymmetricFunctional_def]; intro m n hodd
  simp only [freudFunctional_apply, eval_monomialBiv]
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * freudWeight a b c p)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← integrableOn_univ]
    exact (hasFiniteMoments_def _ _).mp (freudWeight_hasFiniteMoments ha hb c) m n
  rw [Measure.volume_eq_prod, integral_prod _ hf_int]
  have hmn : Odd m ∨ Odd n := by
    rcases m.even_or_odd with ⟨k₁, rfl⟩ | hm
    · rcases n.even_or_odd with ⟨k₂, rfl⟩ | hn
      · obtain ⟨k₃, hk₃⟩ := hodd; omega
      · exact Or.inr hn
    · exact Or.inl hm
  rcases hmn with hm | hn
  · refine integral_real_eq_zero_of_odd fun x ↦ ?_
    have hfun : ∀ y : ℝ, (-x) ^ m * y ^ n * freudWeight a b c (-x, y) =
        -(x ^ m * y ^ n * freudWeight a b c (x, y)) := fun y ↦ by
      rw [neg_pow, hm.neg_one_pow, show freudWeight a b c (-x, y) = freudWeight a b c (x, y) by
        simp only [freudWeight_apply]; congr 1; ring]; ring
    simp_rw [hfun, integral_neg]
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦
      integral_real_eq_zero_of_odd fun y ↦ ?_)
    rw [neg_pow, hn.neg_one_pow, show freudWeight a b c (x, -y) = freudWeight a b c (x, y) by
      simp only [freudWeight_apply]; congr 1; ring]; ring

private theorem gramMatrix_isReverse_self_of_reflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsReflexivePS Q) (d : ℕ) :
    (gramMatrix u Q d d).IsReverse (gramMatrix u Q d d) := by
  have hswap_u := (isReflexiveFunctional_iff_swapVars u).mp hu
  have hswap_Q := (isReflexivePolyVec_iff_swapVars (Q d)).mp (((isReflexivePS_def Q).mp hQ) d)
  rw [Matrix.isReverse_def]; ext i j
  rw [Matrix.rectReverse_apply, gramMatrix_apply, gramMatrix_apply, ← hswap_Q i, ← hswap_Q j,
    ← map_mul, hswap_u]

/-- For `0 < a` and `-2 * a < b`, any MOPS `Q` of `freudFunctional ha hb c` is a reflexive
monic orthogonal polynomial system with `Q_0 = (1)` satisfying the even three-term relations
`x_i Q_n = L_{n,i} Q_{n+1} + D_{n,i} Q_{n-1}` (`C_{n,i} = 0`) with mutually reverse matrices
`D_{n,1} ⇋ D_{n,2}` for all `n ≥ 0`. -/
theorem freud_any_mops_satisfies_even_reflexive_3TR {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b)
    (c : ℝ) {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS (freudFunctional ha hb c) Q) :
    IsReflexivePS Q ∧ (∀ k : Fin 1, Q 0 k = 1) ∧
      ∃ D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ,
        SatisfiesM3TR Q (fun _ ↦ 0) (fun _ ↦ 0) D₁ D₂ ∧ ∀ n : ℕ, (D₁ n).IsReverse (D₂ n) := by
  have hu_pos : IsPosDefFunctional (freudFunctional ha hb c) := freudFunctional_isPosDef ha hb c
  have hu_ref : IsReflexiveFunctional (freudFunctional ha hb c) :=
    freudFunctional_isReflexive ha hb c
  have hu_cs : IsCentrallySymmetricFunctional (freudFunctional ha hb c) :=
    freudFunctional_isCentrallySymmetric ha hb c
  have hQ_eq : Q = detConstructedPoly (freudFunctional ha hb c) :=
    hQ.unique (prop_construction_of_pol hu_pos)
  subst hQ_eq
  have hQ_ref : IsReflexivePS (detConstructedPoly (freudFunctional ha hb c)) :=
    isReflexivePS_detConstructedPoly hu_ref
  obtain ⟨C₁, C₂, D₁, D₂, hm3⟩ := hQ.exists_M3TR
  have hC0 := (isCentrallySymmetricFunctional_iff_M3TR_C_eq_zero hQ hm3).mp hu_cs
  have hC1_eq : C₁ = fun _ ↦ 0 := funext fun n ↦ (hC0 n).1
  have hC2_eq : C₂ = fun _ ↦ 0 := funext fun n ↦ (hC0 n).2
  subst hC1_eq hC2_eq
  refine ⟨hQ_ref, detConstructedPoly_zero _, D₁, D₂, hm3, fun n ↦ ?_⟩
  cases n with
  | zero => rw [Matrix.isReverse_def]; ext i j; exact Fin.elim0 j
  | succ m =>
    have hexp := hQ.m3tr_eq_explicit hm3 m
    have hH1 := gramMatrix_isReverse_self_of_reflexive hu_ref hQ_ref (m + 1)
    have hH0 := gramMatrix_isReverse_self_of_reflexive hu_ref hQ_ref m
    rw [hexp.2.2.1, hexp.2.2.2]
    exact (hH1.mul (L1Matrix_isReverse_L2Matrix m).transpose).mul hH0.inv

/-- For `0 < a` and `-2 * a < b`, the determinantal MOPS `Q` of `freudFunctional ha hb c` is a
reflexive monic orthogonal polynomial system with `Q_0 = (1)` satisfying the even three-term
relations `x_i Q_n = L_{n,i} Q_{n+1} + D_{n,i} Q_{n-1}` (`C_{n,i} = 0`) with mutually reverse
matrices `D_{n,1} ⇋ D_{n,2}` for all `n ≥ 0`. -/
theorem freud_mops_satisfies_even_reflexive_3TR {a b : ℝ} (ha : 0 < a) (hb : -2 * a < b)
    (c : ℝ) :
    let u := freudFunctional ha hb c
    let Q := detConstructedPoly u
    IsMOPS u Q ∧ IsReflexivePS Q ∧ (∀ k : Fin 1, Q 0 k = 1) ∧
      ∃ D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ,
        SatisfiesM3TR Q (fun _ ↦ 0) (fun _ ↦ 0) D₁ D₂ ∧ ∀ n : ℕ, (D₁ n).IsReverse (D₂ n) := by
  have hQ_mops := prop_construction_of_pol (freudFunctional_isPosDef ha hb c)
  exact ⟨hQ_mops, freud_any_mops_satisfies_even_reflexive_3TR ha hb c hQ_mops⟩

end Papers.arxiv_2310_08239
