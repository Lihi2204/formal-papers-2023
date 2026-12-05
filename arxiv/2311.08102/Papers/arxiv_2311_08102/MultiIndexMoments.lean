module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multi-Index Partial Derivatives, Mixed Moments, and Radial Norm-Power Identities

This module develops multi-index partial differentiation on `EuclideanSpace ℝ (Fin m)`, the
characteristic-function mixed-moment differentiation formula for compactly supported finite
measures, odd-order vanishing of radial polynomial partial derivatives at the origin, and the
second-order mixed partial derivative identity for powers and polynomials of the squared Euclidean
norm in A. D. Kolesnik, *Series representations for the characteristic function of the
multidimensional Markov random flight* (`arXiv:2311.08102v1`).

## Main declarations

* **Multi-index direction lists and partial derivative operator**:
  * `Papers.arxiv_2311_08102.multiIndexDirections`,
    `Papers.arxiv_2311_08102.length_multiIndexDirections`,
    `Papers.arxiv_2311_08102.multiIndexDirections_zero`.
  * `Papers.arxiv_2311_08102.iteratedPartialDeriv`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_zero`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_add`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_sub`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_const_smul`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_const_mul`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_mul_const`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_finset_sum`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_comp_clm`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_ofReal`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_prod`.
* **Characteristic-function mixed-moment differentiation formula**:
  * `Papers.arxiv_2311_08102.memLp_id_of_measure_compl_closedBall_eq_zero`,
    `Papers.arxiv_2311_08102.integrable_abs_coord_pow_of_measure_compl_closedBall_eq_zero`,
    `Papers.arxiv_2311_08102.integrable_prod_abs_pow_of_measure_compl_closedBall_eq_zero`,
    `Papers.arxiv_2311_08102.integrable_prod_pow_of_measure_compl_closedBall_eq_zero`,
    `Papers.arxiv_2311_08102.contDiff_charFun_of_measure_compl_closedBall_eq_zero`,
    `Papers.arxiv_2311_08102.integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero`,
    `Papers.arxiv_2311_08102.ofReal_integral_prod_pow_eq_of_real_charFun`,
    `Papers.arxiv_2311_08102.integral_prod_pow_eq_of_real_charFun`.
* **Norm-power second-order partial derivative identity and odd radial vanishing**:
  * `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_sum_sq_pow`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_norm_pow_two_mul`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_fin3_sum_sq_pow`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_fin3_norm_pow_two_mul`,
    `Papers.arxiv_2311_08102.contDiff_eval_norm_sq`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_eval_norm_sq`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_two_fin3_eval_norm_sq`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_norm_pow_two_mul_eq_zero_of_exists_odd`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_eval_norm_sq_eq_zero_of_exists_odd`,
    `Papers.arxiv_2311_08102.iteratedPartialDeriv_one_fin3_eval_norm_sq`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`):

* Section 5 (`\label{eq019}`): `memLp_id_of_measure_compl_closedBall_eq_zero`,
  `integrable_abs_coord_pow_of_measure_compl_closedBall_eq_zero`,
  `integrable_prod_abs_pow_of_measure_compl_closedBall_eq_zero`,
  `integrable_prod_pow_of_measure_compl_closedBall_eq_zero`,
  `contDiff_charFun_of_measure_compl_closedBall_eq_zero`,
  `integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero`,
  `ofReal_integral_prod_pow_eq_of_real_charFun`, `integral_prod_pow_eq_of_real_charFun`.
* Section 5 (`\label{eq28}`, `\label{eq29}`, `\label{eq31}`):
  `iteratedPartialDeriv_two_sum_sq_pow`, `iteratedPartialDeriv_two_norm_pow_two_mul`,
  `iteratedPartialDeriv_two_fin3_sum_sq_pow`, `iteratedPartialDeriv_two_fin3_norm_pow_two_mul`,
  `iteratedPartialDeriv_two_eval_norm_sq`, `iteratedPartialDeriv_two_fin3_eval_norm_sq`.
* Section 5 (odd-order radial derivative vanishing preceding `\label{eq30}`):
  `iteratedPartialDeriv_norm_pow_two_mul_eq_zero_of_exists_odd`,
  `iteratedPartialDeriv_eval_norm_sq_eq_zero_of_exists_odd`,
  `iteratedPartialDeriv_one_fin3_eval_norm_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08102

open Filter Finset MeasureTheory Set
open scoped ContDiff Nat Polynomial RealInnerProductSpace Topology

/-! ### 1. Multi-index direction lists and iterated partial derivatives -/

section MultiIndexDirections

/-- Canonical list of standard basis vectors in `EuclideanSpace ℝ (Fin m)` repeating the `j`-th
unit vector `q j` times across `j : Fin m`. -/
def multiIndexDirections {m : ℕ} (q : Fin m → ℕ) : List (EuclideanSpace ℝ (Fin m)) :=
  (List.finRange m).flatMap fun j ↦ List.replicate (q j) (EuclideanSpace.single j 1)

/-- Definitional equation for `multiIndexDirections`. -/
theorem multiIndexDirections_def {m : ℕ} (q : Fin m → ℕ) :
    multiIndexDirections q =
      (List.finRange m).flatMap fun j ↦ List.replicate (q j) (EuclideanSpace.single j 1) := by
  rw [multiIndexDirections]

@[simp]
theorem length_multiIndexDirections {m : ℕ} (q : Fin m → ℕ) :
    (multiIndexDirections q).length = ∑ j : Fin m, q j := by
  rw [multiIndexDirections_def, List.length_flatMap, Fin.sum_univ_def]; simp

@[simp]
theorem multiIndexDirections_zero {m : ℕ} : multiIndexDirections (0 : Fin m → ℕ) = [] := by
  simp [multiIndexDirections_def]

end MultiIndexDirections

section IteratedPartialDerivBanach

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multi-index iterated partial derivative of `f : EuclideanSpace ℝ (Fin m) → F` of order
`q : Fin m → ℕ` evaluated at `α`. -/
def iteratedPartialDeriv (q : Fin m → ℕ) (f : EuclideanSpace ℝ (Fin m) → F)
    (α : EuclideanSpace ℝ (Fin m)) : F :=
  TauCeti.iteratedFDerivAlong ℝ (multiIndexDirections q) f α

/-- Definitional equation for `iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_def (q : Fin m → ℕ) (f : EuclideanSpace ℝ (Fin m) → F)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q f α = TauCeti.iteratedFDerivAlong ℝ (multiIndexDirections q) f α := by
  rw [iteratedPartialDeriv]

@[simp]
theorem iteratedPartialDeriv_zero (f : EuclideanSpace ℝ (Fin m) → F)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv (0 : Fin m → ℕ) f α = f α := by
  simp [iteratedPartialDeriv_def]

@[simp]
theorem iteratedPartialDeriv_zero_fun (q : Fin m → ℕ) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (0 : EuclideanSpace ℝ (Fin m) → F) α = 0 := by
  simp [iteratedPartialDeriv_def]

/-- Nonzero-order multi-index partial derivative of a constant map vanishes. -/
theorem iteratedPartialDeriv_const_of_ne_zero {q : Fin m → ℕ} (hq : ∑ j : Fin m, q j ≠ 0) (c : F)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun _ ↦ c) α = 0 := by
  rw [iteratedPartialDeriv_def]
  rcases hL : multiIndexDirections q with _ | ⟨v, vs⟩
  · exact absurd (length_multiIndexDirections q ▸ congrArg List.length hL) hq
  · rw [TauCeti.iteratedFDerivAlong_cons_const]; rfl

/-- Locality of `iteratedPartialDeriv`: functions agreeing near `α` have equal multi-index partial
derivatives at `α`. -/
theorem iteratedPartialDeriv_congr_nhds {f g : EuclideanSpace ℝ (Fin m) → F}
    {α : EuclideanSpace ℝ (Fin m)} (h : f =ᶠ[𝓝 α] g) (q : Fin m → ℕ) :
    iteratedPartialDeriv q f α = iteratedPartialDeriv q g α :=
  (h.iteratedFDerivAlong (𝕜 := ℝ) (multiIndexDirections q)).eq_of_nhds

/-- Smoothness of `iteratedPartialDeriv q f` when `f` is `C^n` and `k + ∑ j, q j ≤ n`. -/
theorem contDiff_iteratedPartialDeriv {n k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → F}
    (hf : ContDiff ℝ n f) (q : Fin m → ℕ) (hq : k + ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) :
    ContDiff ℝ k (iteratedPartialDeriv q f) := by
  rw [funext (iteratedPartialDeriv_def q f)]
  exact hf.iteratedFDerivAlong (multiIndexDirections q) (by simpa using hq)

/-- Negation commutes with `iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_neg (q : Fin m → ℕ) (f : EuclideanSpace ℝ (Fin m) → F)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (-f) α = -iteratedPartialDeriv q f α := by
  rw [iteratedPartialDeriv_def, TauCeti.iteratedFDerivAlong_neg]; rfl

/-- Additivity of `iteratedPartialDeriv` for `C^n` maps with `∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_add {n : ℕ∞ω} {f g : EuclideanSpace ℝ (Fin m) → F}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) {q : Fin m → ℕ}
    (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ f x + g x) α =
      iteratedPartialDeriv q f α + iteratedPartialDeriv q g α := by
  change TauCeti.iteratedFDerivAlong ℝ (multiIndexDirections q) (f + g) α = _
  rw [TauCeti.iteratedFDerivAlong_add hf hg (multiIndexDirections q) (by simpa using hq)]; rfl

/-- Subtraction compatibility of `iteratedPartialDeriv` for `C^n` maps with `∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_sub {n : ℕ∞ω} {f g : EuclideanSpace ℝ (Fin m) → F}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) {q : Fin m → ℕ}
    (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ f x - g x) α =
      iteratedPartialDeriv q f α - iteratedPartialDeriv q g α := by
  change TauCeti.iteratedFDerivAlong ℝ (multiIndexDirections q) (f - g) α = _
  rw [TauCeti.iteratedFDerivAlong_sub hf hg (multiIndexDirections q) (by simpa using hq)]; rfl

/-- Scalar multiplication commutes with `iteratedPartialDeriv` for `C^n` maps with
`∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_const_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → F} (hf : ContDiff ℝ n f)
    (c : R) {q : Fin m → ℕ} (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ c • f x) α = c • iteratedPartialDeriv q f α := by
  change TauCeti.iteratedFDerivAlong ℝ (multiIndexDirections q) (c • f) α = _
  rw [TauCeti.iteratedFDerivAlong_const_smul hf c (multiIndexDirections q) (by simpa using hq)]; rfl

/-- Finite sums commute with `iteratedPartialDeriv` when each summand is `C^n` with
`∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_finset_sum {ι : Type*} {n : ℕ∞ω} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → F} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) {q : Fin m → ℕ}
    (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ ∑ i ∈ s, f i x) α =
      ∑ i ∈ s, iteratedPartialDeriv q (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact iteratedPartialDeriv_zero_fun q α
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : ContDiff ℝ n (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ n (fun x ↦ ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [iteratedPartialDeriv_add hfa hfs hq, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Postcomposition by a continuous `ℝ`-linear map commutes with `iteratedPartialDeriv` for `C^n`
maps with `∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → F} (hf : ContDiff ℝ n f)
    {q : Fin m → ℕ} (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ L (f x)) α = L (iteratedPartialDeriv q f α) := by
  rw [iteratedPartialDeriv_def,
    L.iteratedFDerivAlong_comp_left hf (multiIndexDirections q) (by simpa using hq),
    iteratedPartialDeriv_def]

end IteratedPartialDerivBanach

section IteratedPartialDerivAlgebra

/-- Left multiplication by a constant in a normed `ℝ`-algebra commutes with `iteratedPartialDeriv`
for `C^n` maps with `∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_const_mul {m : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → A} (hf : ContDiff ℝ n f) (c : A) {q : Fin m → ℕ}
    (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ c * f x) α = c * iteratedPartialDeriv q f α :=
  iteratedPartialDeriv_comp_clm (ContinuousLinearMap.mul ℝ A c) hf hq α

/-- Right multiplication by a constant in a normed `ℝ`-algebra commutes with `iteratedPartialDeriv`
for `C^n` maps with `∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_mul_const {m : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → A} (hf : ContDiff ℝ n f) (c : A) {q : Fin m → ℕ}
    (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ f x * c) α = iteratedPartialDeriv q f α * c :=
  iteratedPartialDeriv_comp_clm ((ContinuousLinearMap.mul ℝ A).flip c) hf hq α

/-- Coercion from `ℝ` to `ℂ` commutes with `iteratedPartialDeriv` for `C^n` maps with
`∑ j, q j ≤ n`. -/
theorem iteratedPartialDeriv_ofReal {m : ℕ} {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ n f) {q : Fin m → ℕ} (hq : ((∑ j : Fin m, q j : ℕ) : ℕ∞ω) ≤ n)
    (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x ↦ (f x : ℂ)) α = Complex.ofReal (iteratedPartialDeriv q f α) :=
  iteratedPartialDeriv_comp_clm Complex.ofRealCLM hf hq α

private lemma fderiv_prod_coord_single {m : ℕ} {h : Fin m → ℝ → ℝ}
    (hh : ∀ j : Fin m, Differentiable ℝ (h j)) (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, h j (y j)) x
      (EuclideanSpace.single i 1) =
        ∏ j : Fin m, (if j = i then deriv (h j) (x j) else h j (x j)) := by
  let F : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ∏ j : Fin m, h j (y j)
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ x + s • EuclideanSpace.single i (1 : ℝ)
  have hF_diff : DifferentiableAt ℝ F x := by
    change DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ∏ j ∈ Finset.univ, h j (EuclideanSpace.proj j y)) x
    fun_prop
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ F (γ s))
      (fderiv ℝ F x (EuclideanSpace.single i 1)) 0 :=
    (show HasFDerivAt F (fderiv ℝ F x) (γ 0) by simpa [γ] using hF_diff.hasFDerivAt).comp_hasDerivAt
      0 hγ_deriv
  have hFγ : (fun s : ℝ ↦ F (γ s)) =
      fun s : ℝ ↦ h i (x i + s) * ∏ j ∈ Finset.univ.erase i, h j (x j) := by
    funext s; dsimp only [F, γ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  have h1d : HasDerivAt (fun s : ℝ ↦ h i (x i + s) * ∏ j ∈ Finset.univ.erase i, h j (x j))
      (deriv (h i) (x i) * ∏ j ∈ Finset.univ.erase i, h j (x j)) 0 := by
    have hinner : HasDerivAt (fun s : ℝ ↦ x i + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hhi : HasDerivAt (fun s : ℝ ↦ h i (x i + s)) (deriv (h i) (x i)) 0 := by
      simpa [Function.comp_def, add_zero] using (hh i (x i + 0)).hasDerivAt.scomp 0 hinner
    exact hhi.mul_const _
  rw [hFγ] at hcomp_deriv
  rw [hcomp_deriv.unique h1d, ← Finset.mul_prod_erase Finset.univ
    (fun j : Fin m ↦ if j = i then deriv (h j) (x j) else h j (x j)) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])

private lemma natCast_lt_infty (k : ℕ) : (k : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)

private lemma natCast_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  (natCast_lt_infty k).le

private lemma iteratedFDerivAlong_map_single_prod {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : ∀ j : Fin m, ContDiff ℝ ∞ (g j)) (c : Fin m → ℕ) :
    ∀ L : List (Fin m),
      TauCeti.iteratedFDerivAlong ℝ (L.map fun i ↦ EuclideanSpace.single i (1 : ℝ))
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, iteratedDeriv (c j) (g j) (x j)) =
      fun x : EuclideanSpace ℝ (Fin m) ↦
        ∏ j : Fin m, iteratedDeriv (c j + L.count j) (g j) (x j)
  | [] => by simp
  | i :: L => by
    funext x
    rw [List.map_cons, TauCeti.iteratedFDerivAlong_cons_apply,
      iteratedFDerivAlong_map_single_prod hg c L]
    have hdiff : ∀ j : Fin m, Differentiable ℝ (iteratedDeriv (c j + L.count j) (g j)) :=
      fun j ↦ (hg j).differentiable_iteratedDeriv (c j + L.count j) (natCast_lt_infty _)
    rw [fderiv_prod_coord_single hdiff i x]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [List.count_cons_self, ← add_assoc, iteratedDeriv_succ]
    · simp [List.count_cons_of_ne (Ne.symm hji), hji]

private lemma count_flatMap_replicate_of_nodup {m : ℕ} (q : Fin m → ℕ) (i : Fin m) :
    ∀ l : List (Fin m), i ∈ l → l.Nodup →
      (l.flatMap fun j ↦ List.replicate (q j) j).count i = q i
  | [], hmem, _ => by cases hmem
  | a :: l, hmem, hnodup => by
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hmem with rfl | hil
    · have hzero : (l.flatMap fun j ↦ List.replicate (q j) j).count i = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨b, hb, hbi⟩
        exact hnodup.1 ((List.mem_replicate.mp hbi).2 ▸ hb)
      rw [hzero, add_zero, List.count_replicate_self]
    · have hzero : (List.replicate (q a) a).count i = 0 := by
        rw [List.count_eq_zero, List.mem_replicate]
        exact fun h ↦ hnodup.1 (h.2 ▸ hil)
      rw [hzero, zero_add, count_flatMap_replicate_of_nodup q i l hil hnodup.2]

/-- Separable product rule for `iteratedPartialDeriv`: on a product of smooth univariate coordinate
factors `∏ j, g j (x j)`, the `q`-th mixed partial derivative factors as
`∏ j, iteratedDeriv (q j) (g j) (α j)`. -/
theorem iteratedPartialDeriv_prod {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : ∀ j : Fin m, ContDiff ℝ ∞ (g j)) (q : Fin m → ℕ) (α : EuclideanSpace ℝ (Fin m)) :
    iteratedPartialDeriv q (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, g j (x j)) α =
      ∏ j : Fin m, iteratedDeriv (q j) (g j) (α j) := by
  let L : List (Fin m) := (List.finRange m).flatMap fun j ↦ List.replicate (q j) j
  have hmap : L.map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = multiIndexDirections q := by
    simp [L, multiIndexDirections_def, List.map_flatMap, List.map_replicate]
  have hstep := congrFun (iteratedFDerivAlong_map_single_prod hg 0 L) α
  simp only [Pi.zero_apply, iteratedDeriv_zero, zero_add, hmap] at hstep
  rw [iteratedPartialDeriv_def, hstep]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [count_flatMap_replicate_of_nodup q j (List.finRange m)
      (List.mem_finRange j) (List.nodup_finRange m)]

end IteratedPartialDerivAlgebra

/-! ### 2. Characteristic-function mixed-moment differentiation formula -/

section MixedMomentCharFun

variable {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsFiniteMeasure μ]

/-- Any finite measure on `EuclideanSpace ℝ (Fin m)` supported in `Metric.closedBall 0 R` admits
finite `L^p` moments of all orders `p`. -/
theorem memLp_id_of_measure_compl_closedBall_eq_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (p : ENNReal) :
    MemLp id p μ := by
  refine MemLp.of_bound aestronglyMeasurable_id R ?_
  rw [ae_iff]
  convert hμ using 2; ext x; simp [Metric.mem_closedBall, dist_zero_right]

/-- Absolute mixed moments `∏ j, |x j| ^ q j` are integrable under any finite measure supported in
`Metric.closedBall 0 R`. -/
theorem integrable_prod_abs_pow_of_measure_compl_closedBall_eq_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (q : Fin m → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, |x j| ^ q j) μ := by
  rw [← memLp_one_iff_integrable]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, |x j| ^ q j) := by
    change Continuous (fun x ↦ ∏ j ∈ Finset.univ, |EuclideanSpace.proj j x| ^ q j); fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable (∏ j : Fin m, (max R 0) ^ q j) ?_
  filter_upwards [ae_iff.mpr hμ] with x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _)]
  gcongr with j
  exact (PiLp.norm_apply_le x j).trans (hx.trans (le_max_left R 0))

/-- Absolute coordinate moments `|x j| ^ k` are integrable under any finite measure supported in
`Metric.closedBall 0 R`. -/
theorem integrable_abs_coord_pow_of_measure_compl_closedBall_eq_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (j : Fin m) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ |x j| ^ k) μ := by
  convert integrable_prod_abs_pow_of_measure_compl_closedBall_eq_zero hμ (Pi.single j k) using 1
  ext x
  rw [Finset.prod_eq_single j
    (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp

/-- Mixed moments `∏ j, (x j) ^ q j` are integrable under any finite measure supported in
`Metric.closedBall 0 R`. -/
theorem integrable_prod_pow_of_measure_compl_closedBall_eq_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (q : Fin m → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, (x j) ^ q j) μ := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin m, (x j) ^ q j) := by
    change Continuous (fun x ↦ ∏ j ∈ Finset.univ, (EuclideanSpace.proj j x) ^ q j); fun_prop
  refine (integrable_prod_abs_pow_of_measure_compl_closedBall_eq_zero hμ q).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]; simp_rw [abs_pow]; exact le_rfl

/-- The characteristic function of a finite measure supported in `Metric.closedBall 0 R` is smooth
of class `C^∞`. -/
theorem contDiff_charFun_of_measure_compl_closedBall_eq_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) :
    ContDiff ℝ ∞ (MeasureTheory.charFun μ) :=
  MeasureTheory.contDiff_charFun' (n := (⊤ : ℕ∞)) fun k ↦
    memLp_id_of_measure_compl_closedBall_eq_zero hμ k

private lemma list_prod_flatMap {α M : Type*} [CommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma prod_inner_multiIndexDirections {n : ℕ} (q : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∏ i : Fin (multiIndexDirections q).length, ⟪y, (multiIndexDirections q).get i⟫ =
      ∏ j : Fin n, (y j) ^ q j := by
  rw [← List.prod_ofFn]
  have hofFn : (List.ofFn fun i ↦ ⟪y, (multiIndexDirections q).get i⟫) =
      (multiIndexDirections q).map fun v ↦ ⟪y, v⟫ := by
    rw [← List.ofFn_get ((multiIndexDirections q).map fun v ↦ ⟪y, v⟫)]; simp
  rw [hofFn, multiIndexDirections_def, List.map_flatMap, list_prod_flatMap, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  rw [List.map_replicate, List.prod_replicate]; simp [EuclideanSpace.inner_single_right]

/-- Mixed-moment characteristic-function differentiation formula under an `L^{|q|}` moment
assumption. -/
theorem integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero_of_memLp (q : Fin m → ℕ)
    (hint : MemLp id ((∑ j : Fin m, q j : ℕ) : ENNReal) μ) :
    ((∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j) ∂μ : ℝ) : ℂ) =
      (-Complex.I) ^ (∑ j : Fin m, q j) * iteratedPartialDeriv q (MeasureTheory.charFun μ) 0 := by
  let L := multiIndexDirections q
  have hlen : L.length = ∑ j : Fin m, q j := length_multiIndexDirections q
  have hintL : MemLp id (L.length : ENNReal) μ := by rwa [hlen]
  have hderiv : iteratedPartialDeriv q (MeasureTheory.charFun μ) 0 =
      iteratedFDeriv ℝ L.length (MeasureTheory.charFun μ) 0 L.get := by
    conv_lhs =>
      rw [iteratedPartialDeriv_def,
        show multiIndexDirections q = List.ofFn L.get from (List.ofFn_get L).symm]
    exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (MeasureTheory.contDiff_charFun hintL) L.get 0
  rw [hderiv, MeasureTheory.iteratedFDeriv_charFun hintL L.get, ← hlen]
  have hint_eq : (∫ y : EuclideanSpace ℝ (Fin m),
        Complex.ofReal (∏ i : Fin L.length, ⟪y, L.get i⟫) *
          Complex.exp (⟪y, (0 : EuclideanSpace ℝ (Fin m))⟫ * Complex.I) ∂μ) =
      ((∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact congrArg Complex.ofReal (prod_inner_multiIndexDirections q y)
  rw [hint_eq, ← mul_assoc, ← mul_pow]
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  rw [hI, one_pow, one_mul]

/-- Mixed-moment differentiation formula at `α = 0` for the characteristic function of a finite
measure supported in `Metric.closedBall 0 R`. -/
theorem integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (q : Fin m → ℕ) :
    ((∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j) ∂μ : ℝ) : ℂ) =
      (-Complex.I) ^ (∑ j : Fin m, q j) * iteratedPartialDeriv q (MeasureTheory.charFun μ) 0 :=
  integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero_of_memLp q
    (memLp_id_of_measure_compl_closedBall_eq_zero hμ _)

/-- Mixed-moment differentiation formula in terms of a real-valued function `H` satisfying
`(H α : ℂ) = charFun μ α` for a finite measure supported in `Metric.closedBall 0 R`. -/
theorem ofReal_integral_prod_pow_eq_of_real_charFun {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) {H : EuclideanSpace ℝ (Fin m) → ℝ}
    (hH : ∀ α, (H α : ℂ) = MeasureTheory.charFun μ α) (q : Fin m → ℕ) :
    ((∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j) ∂μ : ℝ) : ℂ) =
      (-Complex.I) ^ (∑ j : Fin m, q j) * Complex.ofReal (iteratedPartialDeriv q H 0) := by
  have hH_re : H = fun α ↦ (MeasureTheory.charFun μ α).re :=
    funext fun α ↦ by rw [← hH α, Complex.ofReal_re]
  have hH_cd : ContDiff ℝ ∞ H :=
    hH_re ▸ Complex.reCLM.contDiff.comp (contDiff_charFun_of_measure_compl_closedBall_eq_zero hμ)
  rw [integral_prod_pow_eq_iteratedPartialDeriv_charFun_zero hμ q,
    ← iteratedPartialDeriv_ofReal hH_cd (natCast_le_infty _) 0]
  exact congrArg _ (congrFun (congrArg (iteratedPartialDeriv q) (funext hH).symm) 0)

/-- Real-valued characteristic-function mixed-moment formula for even total order `∑ j, q j = 2 * k`
when `μ` is supported in `Metric.closedBall 0 R` and `(H α : ℂ) = charFun μ α`. -/
theorem integral_prod_pow_eq_of_real_charFun {R : ℝ}
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) {H : EuclideanSpace ℝ (Fin m) → ℝ}
    (hH : ∀ α, (H α : ℂ) = MeasureTheory.charFun μ α) {q : Fin m → ℕ} {k : ℕ}
    (hq : ∑ j : Fin m, q j = 2 * k) :
    ∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j) ∂μ =
      (-1 : ℝ) ^ k * iteratedPartialDeriv q H 0 := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_integral_prod_pow_eq_of_real_charFun hμ hH q, hq,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, pow_mul]
  have hI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by simp [sq]
  rw [hI2]

end MixedMomentCharFun

/-! ### 3. Norm-power second-order partial derivatives and odd-order radial vanishing -/

section RadialNormPowerIdentities

private lemma norm_sq_eq_sum_sq {m : ℕ} (α : EuclideanSpace ℝ (Fin m)) :
    ‖α‖ ^ 2 = ∑ i : Fin m, (α i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_pow_two_mul {m : ℕ} (n : ℕ) :
    ContDiff ℝ ∞ (fun α : EuclideanSpace ℝ (Fin m) ↦ ‖α‖ ^ (2 * n)) := by
  simp_rw [pow_mul, norm_sq_eq_sum_sq]
  exact (ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2).pow n

private lemma iteratedDeriv_pow_zero (s d : ℕ) :
    iteratedDeriv s (fun x : ℝ ↦ x ^ d) 0 = if s = d then (d ! : ℝ) else 0 := by
  rw [iteratedDeriv_pow]
  split_ifs with hsd
  · subst hsd; simp [Nat.descFactorial_self]
  · rcases lt_or_gt_of_ne hsd with hlt | hgt
    · simp [zero_pow (show d - s ≠ 0 by omega)]
    · simp [Nat.descFactorial_of_lt hgt]

private lemma iteratedPartialDeriv_sum_sq_pow_eq_sum_piAntidiag {m : ℕ} (q : Fin m → ℕ) (n : ℕ) :
    iteratedPartialDeriv q (fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ n) 0 =
      ∑ k ∈ Finset.piAntidiag Finset.univ n, (Nat.multinomial Finset.univ k : ℝ) *
        ∏ i : Fin m, (if q i = 2 * k i then ((2 * k i)! : ℝ) else 0) := by
  have hexpand : (fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ n) =
      fun α : EuclideanSpace ℝ (Fin m) ↦
        ∑ k ∈ Finset.piAntidiag Finset.univ n, (Nat.multinomial Finset.univ k : ℝ) •
          ∏ i : Fin m, (α i) ^ (2 * k i) := by
    funext α; rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul]; exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul])
  have hcd_prod : ∀ k : Fin m → ℕ,
      ContDiff ℝ ∞ (fun α : EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin m, (α i) ^ (2 * k i)) := by
    intro k
    change ContDiff ℝ ∞ (fun α ↦ ∏ i ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) i α) ^ (2 * k i))
    fun_prop
  rw [hexpand, iteratedPartialDeriv_finset_sum (n := ∞) _
    (fun k _ ↦ (hcd_prod k).const_smul _) (natCast_le_infty _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedPartialDeriv_const_smul (hcd_prod k) _ (natCast_le_infty _), smul_eq_mul,
    iteratedPartialDeriv_prod (g := fun i (x : ℝ) ↦ x ^ (2 * k i)) (fun _ ↦ by fun_prop) q 0]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by simpa using iteratedDeriv_pow_zero _ _)

/-- Second-order mixed partial derivative of `(∑ i : Fin m, (α i) ^ 2) ^ n` at the origin equals
`(2 * m)‼` when `n = m` and `0` otherwise. -/
theorem iteratedPartialDeriv_two_sum_sq_pow (m n : ℕ) :
    iteratedPartialDeriv (fun _ : Fin m ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ n) 0 =
      if n = m then ((2 * m)‼ : ℝ) else 0 := by
  rw [iteratedPartialDeriv_sum_sq_pow_eq_sum_piAntidiag]
  let k₁ : Fin m → ℕ := fun _ ↦ 1
  have hprod : ∀ k : Fin m → ℕ,
      (∏ i : Fin m, (if 2 = 2 * k i then ((2 * k i)! : ℝ) else 0)) =
        if k = k₁ then (2 : ℝ) ^ m else 0 := by
    intro k
    by_cases hk : k = k₁
    · subst hk; simp [k₁]
    · simp only [hk, ↓reduceIte]
      have hex : ∃ i : Fin m, k i ≠ 1 := by
        by_contra h; push Not at h; exact hk (funext h)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [show ¬ 2 = 2 * k i by omega])
  simp_rw [hprod]
  have hmult : Nat.multinomial Finset.univ k₁ = m ! := by
    simpa [k₁] using Nat.multinomial_spec Finset.univ k₁
  split_ifs with hnm
  · cases hnm
    have hmem : k₁ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) m := by
      rw [Finset.mem_piAntidiag]; simp [k₁]
    rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ by simp [hk]) (fun hk ↦ (hk hmem).elim)]
    simp only [↓reduceIte, hmult]
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← Nat.doubleFactorial_two_mul]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne : k ≠ k₁ := by
      rintro rfl; rw [Finset.mem_piAntidiag] at hk; simp [k₁] at hk; exact hnm hk.symm
    simp [hk_ne]

/-- Second-order mixed partial derivative of `‖α‖ ^ (2 * n)` at `0 : EuclideanSpace ℝ (Fin m)`
equals `(2 * m)‼` when `n = m` and `0` otherwise. -/
theorem iteratedPartialDeriv_two_norm_pow_two_mul (m n : ℕ) :
    iteratedPartialDeriv (fun _ : Fin m ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin m) ↦ ‖α‖ ^ (2 * n)) 0 =
      if n = m then ((2 * m)‼ : ℝ) else 0 := by
  have heq : (fun α : EuclideanSpace ℝ (Fin m) ↦ ‖α‖ ^ (2 * n)) =
      fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ n :=
    funext fun α ↦ by rw [pow_mul, norm_sq_eq_sum_sq]
  rw [heq, iteratedPartialDeriv_two_sum_sq_pow]

/-- Three-dimensional specialization of `iteratedPartialDeriv_two_sum_sq_pow` giving `(6‼ : ℝ)` at
`n = 3` and `0` for `n ≠ 3`. -/
theorem iteratedPartialDeriv_two_fin3_sum_sq_pow (n : ℕ) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ (∑ i : Fin 3, (α i) ^ 2) ^ n) 0 =
      if n = 3 then ((6‼ : ℕ) : ℝ) else 0 :=
  iteratedPartialDeriv_two_sum_sq_pow 3 n

/-- Three-dimensional specialization of `iteratedPartialDeriv_two_norm_pow_two_mul` giving `48` at
`n = 3` and `0` for `n ≠ 3`. -/
theorem iteratedPartialDeriv_two_fin3_norm_pow_two_mul (n : ℕ) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ ‖α‖ ^ (2 * n)) 0 =
      if n = 3 then 48 else 0 := by
  rw [iteratedPartialDeriv_two_norm_pow_two_mul]
  have h6 : (2 * 3)‼ = 48 := by decide
  rw [h6]; norm_num

/-- Smoothness (`C^∞`) of any polynomial evaluated at the squared Euclidean norm `‖α‖ ^ 2`. -/
theorem contDiff_eval_norm_sq {m : ℕ} (P : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) := by
  have heval : (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) =
      fun α ↦ ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * ‖α‖ ^ (2 * n) :=
    funext fun α ↦ (P.eval_eq_sum_range _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul])
  rw [heval]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_norm_pow_two_mul n)

/-- Applying the second-order mixed partial derivative `∂^{2m} / (∂α_1^2 ⋯ ∂α_m^2)` at `0` to a
radial polynomial `P.eval (‖α‖ ^ 2)` extracts `(2 * m)‼ * P.coeff m`. -/
theorem iteratedPartialDeriv_two_eval_norm_sq {m : ℕ} (P : Polynomial ℝ) :
    iteratedPartialDeriv (fun _ : Fin m ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) 0 =
      ((2 * m)‼ : ℝ) * P.coeff m := by
  have heval : (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) =
      fun α ↦ ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n • (‖α‖ ^ (2 * n)) :=
    funext fun α ↦ (P.eval_eq_sum_range _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul, smul_eq_mul])
  rw [heval, iteratedPartialDeriv_finset_sum (n := ∞) _
    (fun n _ ↦ (contDiff_norm_pow_two_mul n).const_smul _) (natCast_le_infty _)]
  have hsum : ∀ n ∈ Finset.range (P.natDegree + 1),
      iteratedPartialDeriv (fun _ : Fin m ↦ 2)
        (fun α : EuclideanSpace ℝ (Fin m) ↦ P.coeff n • ‖α‖ ^ (2 * n)) 0 =
        if n = m then ((2 * m)‼ : ℝ) * P.coeff m else 0 := by
    intro n _
    rw [iteratedPartialDeriv_const_smul (contDiff_norm_pow_two_mul n) _ (natCast_le_infty _),
      smul_eq_mul, iteratedPartialDeriv_two_norm_pow_two_mul]
    split_ifs with hnm <;> [subst hnm; skip] <;> ring
  rw [Finset.sum_congr rfl hsum]
  by_cases hm : m ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_ite_eq' _ _ _]; simp [hm]
  · rw [Finset.mem_range, not_lt] at hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]
    exact Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_range] at hn; simp [show n ≠ m by omega]

/-- Three-dimensional specialization of `iteratedPartialDeriv_two_eval_norm_sq`: applying
`∂^6 / (∂α_1^2 ∂α_2^2 ∂α_3^2)` at `0` to `P.eval (‖α‖ ^ 2)` yields `48 * P.coeff 3`. -/
theorem iteratedPartialDeriv_two_fin3_eval_norm_sq (P : Polynomial ℝ) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 2)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ P.eval (‖α‖ ^ 2)) 0 = 48 * P.coeff 3 := by
  rw [iteratedPartialDeriv_two_eval_norm_sq]
  have h6 : (2 * 3)‼ = 48 := by decide
  rw [h6]; norm_num

/-- Any multi-index partial derivative of `(∑ i, (α i) ^ 2) ^ k` at `0` with at least one odd
coordinate order vanishes. -/
theorem iteratedPartialDeriv_sum_sq_pow_eq_zero_of_exists_odd {m : ℕ} {q : Fin m → ℕ}
    (hq : ∃ j : Fin m, Odd (q j)) (k : ℕ) :
    iteratedPartialDeriv q
      (fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ k) 0 = 0 := by
  rcases hq with ⟨j₀, hj₀⟩
  rw [iteratedPartialDeriv_sum_sq_pow_eq_sum_piAntidiag]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  suffices hzero : (∏ i : Fin m, (if q i = 2 * r i then ((2 * r i)! : ℝ) else 0)) = 0 by
    rw [hzero, mul_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  have hne : q j₀ ≠ 2 * r j₀ := by rcases hj₀ with ⟨s, hs⟩; omega
  simp [hne]

/-- Any multi-index partial derivative of `‖α‖ ^ (2 * k)` at `0` with at least one odd coordinate
order vanishes. -/
theorem iteratedPartialDeriv_norm_pow_two_mul_eq_zero_of_exists_odd {m : ℕ} {q : Fin m → ℕ}
    (hq : ∃ j : Fin m, Odd (q j)) (k : ℕ) :
    iteratedPartialDeriv q (fun α : EuclideanSpace ℝ (Fin m) ↦ ‖α‖ ^ (2 * k)) 0 = 0 := by
  have heq : (fun α : EuclideanSpace ℝ (Fin m) ↦ ‖α‖ ^ (2 * k)) =
      fun α : EuclideanSpace ℝ (Fin m) ↦ (∑ i : Fin m, (α i) ^ 2) ^ k :=
    funext fun α ↦ by rw [pow_mul, norm_sq_eq_sum_sq]
  rw [heq, iteratedPartialDeriv_sum_sq_pow_eq_zero_of_exists_odd hq k]

/-- Any multi-index partial derivative of `P.eval (‖α‖ ^ 2)` at `0` with at least one odd
coordinate order vanishes. -/
theorem iteratedPartialDeriv_eval_norm_sq_eq_zero_of_exists_odd {m : ℕ} {q : Fin m → ℕ}
    (hq : ∃ j : Fin m, Odd (q j)) (P : Polynomial ℝ) :
    iteratedPartialDeriv q (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) 0 = 0 := by
  have heval : (fun α : EuclideanSpace ℝ (Fin m) ↦ P.eval (‖α‖ ^ 2)) =
      fun α ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (‖α‖ ^ (2 * k)) :=
    funext fun α ↦ (P.eval_eq_sum_range _).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul, smul_eq_mul])
  rw [heval, iteratedPartialDeriv_finset_sum (n := ∞) _
    (fun k _ ↦ (contDiff_norm_pow_two_mul k).const_smul _) (natCast_le_infty _)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [iteratedPartialDeriv_const_smul (contDiff_norm_pow_two_mul k) _ (natCast_le_infty _),
    iteratedPartialDeriv_norm_pow_two_mul_eq_zero_of_exists_odd hq k, smul_zero]

/-- Three-dimensional first mixed partial derivative `∂^3 / (∂α_1 ∂α_2 ∂α_3)` at `0` of any radial
polynomial `P.eval (‖α‖ ^ 2)` vanishes. -/
theorem iteratedPartialDeriv_one_fin3_eval_norm_sq (P : Polynomial ℝ) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 1)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ P.eval (‖α‖ ^ 2)) 0 = 0 :=
  iteratedPartialDeriv_eval_norm_sq_eq_zero_of_exists_odd ⟨0, odd_one⟩ P

end RadialNormPowerIdentities

end Papers.arxiv_2311_08102

end
