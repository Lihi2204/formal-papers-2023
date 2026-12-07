module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v2, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2310_14818.Definitions

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-!
# Primary Catastrophe Forms, Subrank Reduction, and Exact B/G Formulas

Formalization of primary catastrophe forms, full-subrank characterization and
dimension reduction, exact `\mathcal{B}`- and `\mathcal{G}`-determinant formulas, and
genuine-carrier counterexamples to source exponent and subrank slips
from Mike R. Jeffrey, *Elementary catastrophes underlying bifurcations of vector fields and PDEs*
(`arXiv:2310.14818v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_14818.primaryScalar` (with `_def`, `_apply`, `_zero_left`,
  `_zero_left_succ`), `Papers.arxiv_2310_14818.contDiff_primaryScalar`,
  `Papers.arxiv_2310_14818.contDiff_primaryScalar_prod`,
  `Papers.arxiv_2310_14818.iteratedDeriv_primaryScalar`,
  `Papers.arxiv_2310_14818.iteratedDeriv_r_primaryScalar`,
  `Papers.arxiv_2310_14818.iteratedDeriv_succ_primaryScalar`,
  `Papers.arxiv_2310_14818.iteratedDeriv_lt_primaryScalar_zero`: scalar primary unfolding API.
* `Papers.arxiv_2310_14818.primaryField` (`_def`, `_apply`),
  `Papers.arxiv_2310_14818.primaryParamField` (`_def`, `_apply`),
  `Papers.arxiv_2310_14818.paramSlice_primaryParamField`,
  `Papers.arxiv_2310_14818.contDiff_primaryField`,
  `Papers.arxiv_2310_14818.contDiff_primaryParamField`,
  `Papers.arxiv_2310_14818.jacobianMap_primaryField`: primary vector fields and Jacobians.
* `Papers.arxiv_2310_14818.hasFullSubrankAt_primaryField_iff`,
  `Papers.arxiv_2310_14818.subrank_primaryField_le_sub_two`,
  `Papers.arxiv_2310_14818.subrank_primaryField_eq_sub_two`,
  `Papers.arxiv_2310_14818.subrank_primaryField_fin_three_le_one`,
  `Papers.arxiv_2310_14818.hasFullSubrankAt_primaryField_trunc_fin_two`,
  `Papers.arxiv_2310_14818.primaryField_line547_lam_zero_counterexample`,
  `Papers.arxiv_2310_14818.primaryField_line548_dim_four_counterexample`: subrank and errata.
* `Papers.arxiv_2310_14818.primaryProdFactor` (`_def`, `_apply`),
  `Papers.arxiv_2310_14818.bDetSeq_primaryField`, `Papers.arxiv_2310_14818.bDet_primaryField`,
  `Papers.arxiv_2310_14818.bDetSeq_primaryField_eq_counts`,
  `Papers.arxiv_2310_14818.gDetSeq_primaryParamField`,
  `Papers.arxiv_2310_14818.gDet_primaryParamField`,
  `Papers.arxiv_2310_14818.gDetSeq_primaryParamField_eq_counts`,
  `Papers.arxiv_2310_14818.isUnderlyingCatastropheAt_primaryParamField_iff`,
  `Papers.arxiv_2310_14818.isFullUnderlyingCatastropheAt_primaryParamField_iff`,
  `Papers.arxiv_2310_14818.primaryBG_gDet_exponent_counterexample`,
  `Papers.arxiv_2310_14818.primaryBG_bDetSeq_exponent_counterexample`,
  `Papers.arxiv_2310_14818.primaryBG_gDetSeq_exponent_counterexample`: exact formulas,
  catastrophe characterizations, and exponent counterexamples.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v2`): Sections
  `\label{sec:intro}` (`\label{primary}`, lines 202–210), `\label{sec:bg}` (lines 545–549), and
  `\label{sec:Gfull}` (`\label{primaryBG}`, lines 854–875).

## Formalization Notes

* Section 3 (lines 547–548) writes `k_i ≠ 0` for `\tau_i ≠ 0`, omits `\lambda_i ≠ 0` in full
  subrank (`primaryField_line547_lam_zero_counterexample`), and writes
  `\mathrm{subrank}\,F(0) = 1` when `\tau_i = 0` for `i > 2`, whereas exact subrank is `n - 2`
  (`subrank_primaryField_eq_sub_two`, `primaryField_line548_dim_four_counterexample`).
* Section 4.4 (`\label{primaryBG}`, line 865) gives exponent `r + 1` on `\lambda_2 \cdots
  \lambda_n` in `\mathcal{G}_r`, whereas the true exponent is `r(r + 1)/2 + 1`
  (`gDet_primaryParamField`, `primaryBG_gDet_exponent_counterexample`).
* Section 4.4 (lines 869–872) states `-r \le p_i, q_i \le 0` and `-r - 1 \le s_i, t_i \le 0`,
  whereas `q_i, t_i \ge 0` (`> 0` when `i` is selected) and `s_2 = -6 < -5` at `r = 4`,
  `K = (2, 2, 2)` (`primaryBG_bDetSeq_exponent_counterexample`,
  `primaryBG_gDetSeq_exponent_counterexample`).
-/

public section
open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Primary forms and derivatives -/

section PrimaryForm

private noncomputable def coordProj {ι : Type*} (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
private lemma coordProj_single {ι : Type*} [DecidableEq ι] (i j : ι) :
    coordProj i (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  simp [coordProj, Pi.single_apply]

/-- Scalar primary unfolding `f(x₁, α) = x₁^{r+1} + ∑_{i<r} α_i x₁^i`. -/
def primaryScalar (r : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) : ℝ :=
  x₁ ^ (r + 1) + ∑ i : Fin r, α i * x₁ ^ i.val
/-- Definitional equation for `Papers.arxiv_2310_14818.primaryScalar`. -/
theorem primaryScalar_def (r : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) :
    primaryScalar r x₁ α = x₁ ^ (r + 1) + ∑ i : Fin r, α i * x₁ ^ i.val := by rfl
/-- Evaluation formula for `Papers.arxiv_2310_14818.primaryScalar`. -/
@[simp, grind =] theorem primaryScalar_apply (r : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) :
    primaryScalar r x₁ α = x₁ ^ (r + 1) + ∑ i : Fin r, α i * x₁ ^ i.val := by rfl
/-- Value of `primaryScalar` at `x₁ = 0`. -/
theorem primaryScalar_zero_left (r : ℕ) (α : Fin r → ℝ) :
    primaryScalar r 0 α = if h : 0 < r then α ⟨0, h⟩ else 0 := by
  rw [primaryScalar_def, zero_pow (Nat.succ_ne_zero r), zero_add]; split_ifs with hr
  · rw [Finset.sum_eq_single ⟨0, hr⟩ (fun i _ hi ↦ by simp [zero_pow fun h0 ↦ hi (Fin.ext h0)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · have : IsEmpty (Fin r) := ⟨fun i ↦ hr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩; simp
/-- Value of `primaryScalar` at `x₁ = 0` for positive codimension `m + 1`. -/
theorem primaryScalar_zero_left_succ (m : ℕ) (α : Fin (m + 1) → ℝ) :
    primaryScalar (m + 1) 0 α = α 0 := by rw [primaryScalar_zero_left]; simp
/-- Smoothness of `t ↦ primaryScalar r t α`. -/
theorem contDiff_primaryScalar (r : ℕ) (α : Fin r → ℝ) :
    ContDiff ℝ ∞ (fun t ↦ primaryScalar r t α) := by simp only [primaryScalar_apply]; fun_prop
/-- Joint `C^∞` smoothness of `(t, α) ↦ primaryScalar r t α`. -/
theorem contDiff_primaryScalar_prod (r : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) ↦ primaryScalar r p.1 p.2) := by
  simp only [primaryScalar_apply]; exact (contDiff_fst.pow (r + 1)).add (ContDiff.sum fun i _ ↦
    ((coordProj i).contDiff.comp contDiff_snd).mul (contDiff_fst.pow i.val))
/-- Exact `k`-th derivative formula for `primaryScalar`. -/
theorem iteratedDeriv_primaryScalar (r k : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) :
    iteratedDeriv k (fun t ↦ primaryScalar r t α) x₁ = ((r + 1).descFactorial k : ℝ) *
      x₁ ^ (r + 1 - k) + ∑ i : Fin r, α i * ((i.val.descFactorial k : ℝ) * x₁ ^ (i.val - k)) := by
  rw [show (fun t ↦ primaryScalar r t α) = (fun t ↦ t ^ (r + 1)) +
      fun t ↦ ∑ i : Fin r, α i * t ^ i.val from by ext t; simp,
    iteratedDeriv_add (by fun_prop) ((ContDiff.sum fun i _ ↦ by fun_prop).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)), iteratedDeriv_pow,
    iteratedDeriv_fun_sum fun i _ ↦ (by fun_prop : ContDiffAt ℝ k (fun t ↦ α i * t ^ i.val) _)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow])
/-- Exact `r`-th derivative of `primaryScalar`: `f^{(r)}(x₁) = (r + 1)! x₁`. -/
theorem iteratedDeriv_r_primaryScalar (r : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) :
    iteratedDeriv r (fun t ↦ primaryScalar r t α) x₁ = ((r + 1).factorial : ℝ) * x₁ := by
  rw [iteratedDeriv_primaryScalar, Nat.add_sub_cancel_left, pow_one,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right, Nat.factorial_succ,
    mul_comm (r + 1), Finset.sum_eq_zero fun i _ ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt]; simp, add_zero]
/-- Exact `(r + 1)`-th derivative of `primaryScalar`: `f^{(r + 1)}(x₁) = (r + 1)!`. -/
theorem iteratedDeriv_succ_primaryScalar (r : ℕ) (x₁ : ℝ) (α : Fin r → ℝ) :
    iteratedDeriv (r + 1) (fun t ↦ primaryScalar r t α) x₁ = ((r + 1).factorial : ℝ) := by
  rw [iteratedDeriv_succ, funext (fun t ↦ iteratedDeriv_r_primaryScalar r t α)]; simp
/-- Exact `k`-th derivative of `primaryScalar` at `x₁ = 0` for `k < r`: `f^{(k)}(0) = k! α_k`. -/
theorem iteratedDeriv_lt_primaryScalar_zero {r k : ℕ} (hk : k < r) (α : Fin r → ℝ) :
    iteratedDeriv k (fun t ↦ primaryScalar r t α) 0 = (k.factorial : ℝ) * α ⟨k, hk⟩ := by
  rw [iteratedDeriv_primaryScalar, zero_pow (by omega), mul_zero, zero_add,
    Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi ↦ by
      rcases Nat.lt_trichotomy i.val k with h | h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      · exact absurd (Fin.ext h) hi
      · rw [zero_pow (by omega)]; simp) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Nat.descFactorial_self, mul_comm]

/-- Primary-form field `(f(x₁) + ∑_{j>0} τ_j x_j, λ₂ x₂, ..., λ_n x_n)`. -/
def primaryField {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i = 0 then f (x 0) + ∑ j : Fin n, (if j = 0 then 0 else τ j * x j) else lam i * x i
/-- Definitional equation for `Papers.arxiv_2310_14818.primaryField`. -/
theorem primaryField_def {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : primaryField τ lam f x i =
      if i = 0 then f (x 0) + ∑ j : Fin n, (if j = 0 then 0 else τ j * x j)
      else lam i * x i := by rfl
/-- Evaluation formula for `Papers.arxiv_2310_14818.primaryField`. -/
@[simp, grind =] theorem primaryField_apply {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (f : ℝ → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : primaryField τ lam f x i =
      if i = 0 then f (x 0) + ∑ j : Fin n, (if j = 0 then 0 else τ j * x j)
      else lam i * x i := by rfl
/-- Parametrized primary-form vector field built from `primaryScalar`. -/
def primaryParamField {n r : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (p : (Fin n → ℝ) × (Fin r → ℝ))
    (i : Fin n) : ℝ := primaryField τ lam (fun t ↦ primaryScalar r t p.2) p.1 i
/-- Definitional equation for `Papers.arxiv_2310_14818.primaryParamField`. -/
theorem primaryParamField_def {n r : ℕ} [NeZero n] (τ lam : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin r → ℝ)) (i : Fin n) : primaryParamField τ lam p i =
      primaryField τ lam (fun t ↦ primaryScalar r t p.2) p.1 i := by rfl
/-- Evaluation formula for `Papers.arxiv_2310_14818.primaryParamField`. -/
@[simp, grind =] theorem primaryParamField_apply {n r : ℕ} [NeZero n] (τ lam : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin r → ℝ)) (i : Fin n) : primaryParamField τ lam p i =
      if i = 0 then (p.1 0 ^ (r + 1) + ∑ k : Fin r, p.2 k * p.1 0 ^ k.val) +
        ∑ j : Fin n, (if j = 0 then 0 else τ j * p.1 j) else lam i * p.1 i := by rfl
/-- Parameter slices of `primaryParamField` recover `primaryField` on `primaryScalar`. -/
theorem paramSlice_primaryParamField {n r : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (α : Fin r → ℝ) :
    paramSlice (primaryParamField (n := n) (r := r) τ lam) α =
      primaryField τ lam (fun t ↦ primaryScalar r t α) := by ext x i; simp [paramSlice_apply]
/-- Smoothness of `primaryField τ lam f` whenever `f` is `C^N`. -/
theorem contDiff_primaryField {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ} {N : WithTop ℕ∞}
    (hf : ContDiff ℝ N f) : ContDiff ℝ N (primaryField τ lam f) :=
  contDiff_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [primaryField_apply, ↓reduceIte]
      refine (hf.comp (coordProj (0 : Fin n)).contDiff).add (ContDiff.sum fun j _ ↦ ?_)
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      exacts [contDiff_const, contDiff_const.mul (coordProj j).contDiff]
    · simp only [primaryField_apply, hi, ↓reduceIte]
      exact contDiff_const.mul (coordProj i).contDiff
/-- Joint `C^∞` smoothness of `primaryParamField`. -/
theorem contDiff_primaryParamField {n r : ℕ} [NeZero n] (τ lam : Fin n → ℝ) :
    ContDiff ℝ ∞ (primaryParamField (n := n) (r := r) τ lam) :=
  contDiff_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [primaryParamField_apply, ↓reduceIte]
      refine ((contDiff_primaryScalar_prod r).comp (f := fun p : (Fin n → ℝ) × (Fin r → ℝ) ↦
        (p.1 0, p.2)) (((coordProj (0 : Fin n)).contDiff.comp contDiff_fst).prodMk
          contDiff_snd)).add (ContDiff.sum fun j _ ↦ ?_)
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      exacts [contDiff_const, contDiff_const.mul ((coordProj j).contDiff.comp contDiff_fst)]
    · simp only [primaryParamField_apply, hi, ↓reduceIte]
      exact contDiff_const.mul ((coordProj i).contDiff.comp contDiff_fst)
/-- Exact Jacobian matrix of `primaryField τ lam f` at `x` when `f` is differentiable at `x 0`. -/
theorem jacobianMap_primaryField {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f (x 0)) : jacobianMap (primaryField τ lam f) x =
      Matrix.of fun i j : Fin n ↦ if i = 0 then (if j = 0 then deriv f (x 0) else τ j)
        else (if i = j then lam i else 0) := by
  ext i j; rw [jacobianMap_apply]; by_cases hi : i = 0
  · subst hi; have h0 := hf.hasDerivAt.comp_hasFDerivAt x (coordProj (0 : Fin n)).hasFDerivAt
    have hsum : HasFDerivAt
        (fun y : Fin n → ℝ ↦ ∑ k : Fin n, if k = 0 then (0 : ℝ) else τ k * y k)
        (∑ k : Fin n, if k = 0 then 0 else τ k • coordProj k) x :=
      HasFDerivAt.fun_sum fun k _ ↦ by
        by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
        exacts [hasFDerivAt_const (0 : ℝ) x, (coordProj k).hasFDerivAt.const_mul (τ k)]
    rw [show (fun y : Fin n → ℝ ↦ primaryField τ lam f y 0) = f ∘ coordProj 0 +
        fun y ↦ ∑ k : Fin n, if k = 0 then 0 else τ k * y k from by ext y; simp [coordProj],
      (h0.add hsum).fderiv]
    simp only [Matrix.of_apply, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum,
      Finset.sum_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        by_cases h0 : k = 0 <;> simp [h0, coordProj_single, hk])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    by_cases hj : j = 0 <;> simp [hj, Ne.symm, coordProj_single]
  · rw [show (fun y : Fin n → ℝ ↦ primaryField τ lam f y i) = fun y ↦ lam i * (coordProj i) y
        from by ext y; simp [hi, coordProj],
      ((coordProj i).hasFDerivAt.const_mul (lam i)).fderiv]; simp [hi, coordProj_single]
end PrimaryForm

/-! ### 2. Subrank characterization and dimension reduction -/
section SubrankPrimary

/-- Full subrank characterization for `primaryField τ lam f` at `deriv f (x 0) = 0`:
`HasFullSubrankAt (primaryField τ lam f) x ↔ ∀ i ≠ 0, τ i ≠ 0 ∧ lam i ≠ 0`. -/
theorem hasFullSubrankAt_primaryField_iff {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hdf : deriv f (x 0) = 0) :
    HasFullSubrankAt (primaryField τ lam f) x ↔ ∀ i : Fin n, i ≠ 0 → τ i ≠ 0 ∧ lam i ≠ 0 := by
  rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_linearIndependent,
    jacobianMap_primaryField τ lam hf]
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    if i = 0 then (if j = 0 then deriv f (x 0) else τ j) else (if i = j then lam i else 0)
  have hsum (j : Fin n) (c : {k : Fin n // k ≠ j} → ℝ) {m : Fin n} (hm : m ≠ 0) :
      (∑ k : {k : Fin n // k ≠ j}, c k • J k.1) m =
        (if h0 : (0 : Fin n) ≠ j then c ⟨0, h0⟩ * τ m else 0) +
        (if hmj : m ≠ j then c ⟨m, hmj⟩ * lam m else 0) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm (k : {k : Fin n // k ≠ j}) : c k * J k.1 m =
        (if k.1 = 0 then c k * τ m else 0) + (if k.1 = m then c k * lam m else 0) := by
      by_cases hk0 : k.1 = 0; · simp [J, hk0, hm, Ne.symm hm]
      · by_cases hkm : k.1 = m <;> simp [J, hk0, hkm, hm]
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    · split_ifs with h0
      · rw [Finset.sum_eq_single ⟨0, h0⟩ (fun k _ hk ↦ by
            simp [show k.1 ≠ 0 from fun h ↦ hk (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ k.2) h0
    · split_ifs with hmj
      · rw [Finset.sum_eq_single ⟨m, hmj⟩ (fun k _ hk ↦ by
            simp [show k.1 ≠ m from fun h ↦ hk (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ k.2) hmj
  change (∀ j : Fin n, LinearIndependent ℝ (fun i : {i : Fin n // i ≠ j} ↦ J i)) ↔ _
  refine ⟨fun hli ↦ ?_, fun htl j ↦ Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_⟩
  · have hlam (i : Fin n) (hi : i ≠ 0) : lam i ≠ 0 := fun h0 ↦
      (hli 0).ne_zero ⟨i, hi⟩ (by ext m; simp [J, hi, h0])
    refine fun i hi ↦ ⟨fun hτ ↦ ?_, hlam i hi⟩
    let c : {k : Fin n // k ≠ i} → ℝ := fun k ↦ if k.1 = 0 then 1 else -(τ k.1 / lam k.1)
    have h0 := (Fintype.linearIndependent_iff.mp (hli i) c (by
      ext m; by_cases hm : m = 0
      · subst hm; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k.1 = 0 <;> simp [J, hk, hdf]
      · rw [hsum i c hm]; by_cases hmi : m = i; · simp [hmi, hi.symm, hτ]
        · simp [c, hi.symm, hmi, hm, neg_mul, div_mul_cancel₀ _ (hlam m hm)])) ⟨0, hi.symm⟩
    simp [c] at h0
  · have hc0 (h0 : (0 : Fin n) ≠ j) : c ⟨0, h0⟩ = 0 := by
      have h := congrFun hc j; rw [hsum j c h0.symm] at h; simp [h0] at h
      exact h.resolve_right (htl j h0.symm).1
    by_cases hk0 : k.1 = 0; · exact (congrArg c (Subtype.ext hk0)).trans (hc0 (hk0 ▸ k.2))
    · have h : (∑ i : {i : Fin n // i ≠ j}, c i • J i.1) k.1 = 0 := by rw [hc]; rfl
      rw [hsum j c hk0, show (if h0 : (0 : Fin n) ≠ j then c ⟨0, h0⟩ * τ k.1 else 0) = 0 by
        split_ifs with h0; exacts [by simp [hc0 h0], rfl], zero_add] at h
      split_ifs at h with hmj
      exacts [(mul_eq_zero.mp h).resolve_right (htl k.1 hk0).2, absurd k.2 hmj]

private lemma card_subtype_ne_zero_ne {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    Fintype.card {m : Fin n // m ≠ 0 ∧ m ≠ j} = n - 2 := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun m : Fin n ↦ m ≠ 0 ∧ m ≠ j) =
      (Finset.univ.erase (0 : Fin n)).erase j by ext m; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_fin]; omega

/-- Dimension reduction: for `n ≥ 3`, if `deriv f (x 0) = 0` and `τ i = 0` for `1 < i.val`,
then `subrank (primaryField τ lam f) x ≤ n - 2 < n - 1` and full subrank fails. -/
theorem subrank_primaryField_le_sub_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ lam : Fin n → ℝ)
    {f : ℝ → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hdf : deriv f (x 0) = 0)
    (hτ : ∀ i : Fin n, 1 < i.val → τ i = 0) :
    subrank (primaryField τ lam f) x ≤ n - 2 ∧ subrank (primaryField τ lam f) x < n - 1 ∧
      ¬ HasFullSubrankAt (primaryField τ lam f) x := by
  let j₀ : Fin n := ⟨2, by omega⟩; have hj₀0 : j₀ ≠ 0 := fun h ↦ by simp [j₀] at h
  let A := (jacobianMap (primaryField τ lam f) x).updateRow j₀ 0
  let B := {m : Fin n // m ≠ 0 ∧ m ≠ j₀}
  let V := Submodule.span ℝ (Set.range fun m : B ↦ (Pi.single m.1 (1 : ℝ) : Fin n → ℝ))
  have hle : Submodule.span ℝ (Set.range A.row) ≤ V := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
    subst hi; by_cases hij : i = j₀
    · subst hij; rw [show A.row j₀ = 0 by ext s; simp [A]]; exact V.zero_mem
    · by_cases hi0 : i = 0
      · subst hi0; let b₁ : B := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], by simp [j₀, Fin.ext_iff]⟩
        rw [show A.row 0 = τ b₁.1 • (Pi.single b₁.1 (1 : ℝ) : Fin n → ℝ) by
          ext s; simp only [A, Matrix.row_apply, Matrix.updateRow_ne (Ne.symm hj₀0),
            jacobianMap_primaryField τ lam hf]
          by_cases hs0 : s = 0; · simp [hs0, hdf, b₁]
          · by_cases hs1 : s = b₁.1; · simp [hs1, b₁]
            · have : s.val ≠ 0 := fun h ↦ hs0 (Fin.ext h)
              have : s.val ≠ 1 := fun h ↦ hs1 (Fin.ext h)
              simp [hs0, hτ s (by omega), Ne.symm hs1]]
        exact V.smul_mem _ (Submodule.subset_span ⟨b₁, rfl⟩)
      · rw [show A.row i = lam i • (Pi.single (⟨i, hi0, hij⟩ : B).1 (1 : ℝ) : Fin n → ℝ) by
          ext s; simp [A, Matrix.updateRow_ne hij, jacobianMap_primaryField τ lam hf, hi0,
            Pi.single_apply, eq_comm]]
        exact V.smul_mem _ (Submodule.subset_span ⟨⟨i, hi0, hij⟩, rfl⟩)
  have hsub : subrank (primaryField τ lam f) x ≤ n - 2 := by
    rw [subrank_def]
    refine ((jacobianMap (primaryField τ lam f) x).minRowDeletionRank_le j₀).trans (by
      rw [Matrix.rank_eq_finrank_span_row]; exact (Submodule.finrank_mono hle).trans
        ((finrank_range_le_card (R := ℝ) _).trans_eq (card_subtype_ne_zero_ne hj₀0)))
  exact ⟨hsub, by omega, fun hf ↦ by rw [hasFullSubrankAt_iff] at hf; omega⟩

/-- Exact subrank under dimension reduction: for `n ≥ 3`, when `deriv f (x 0) = 0`, `τ i = 0` for
`1 < i.val`, and `lam i ≠ 0` for `i ≠ 0`, `subrank (primaryField τ lam f) x = n - 2`. -/
theorem subrank_primaryField_eq_sub_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ lam : Fin n → ℝ)
    {f : ℝ → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hdf : deriv f (x 0) = 0)
    (hτ : ∀ i : Fin n, 1 < i.val → τ i = 0) (hlam : ∀ i : Fin n, i ≠ 0 → lam i ≠ 0) :
    subrank (primaryField τ lam f) x = n - 2 := by
  refine le_antisymm (subrank_primaryField_le_sub_two hn τ lam hf hdf hτ).1 ?_
  rw [subrank_def, Matrix.le_minRowDeletionRank_iff]; intro j
  let A := (jacobianMap (primaryField τ lam f) x).updateRow j 0
  let B := {m : Fin n // m ≠ 0 ∧ m ≠ j}
  let V := Submodule.span ℝ (Set.range fun m : B ↦ (Pi.single m.1 (1 : ℝ) : Fin n → ℝ))
  have hle : V ≤ Submodule.span ℝ (Set.range A.row) := Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦ by
    subst hm; dsimp only
    have hrow : A.row m.1 = lam m.1 • (Pi.single m.1 (1 : ℝ) : Fin n → ℝ) := by
      ext s; simp [A, Matrix.updateRow_ne m.2.2, jacobianMap_primaryField τ lam hf, m.2.1,
        Pi.single_apply, eq_comm]
    rw [show (Pi.single m.1 (1 : ℝ) : Fin n → ℝ) = (lam m.1)⁻¹ • A.row m.1 by
      rw [hrow, smul_smul, inv_mul_cancel₀ (hlam m.1 m.2.1), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.1, rfl⟩)
  have hli : LinearIndependent ℝ (fun m : B ↦ (Pi.single m.1 (1 : ℝ) : Fin n → ℝ)) :=
    Fintype.linearIndependent_iff.mpr fun c hc m ↦ by
      have hm : (∑ b : B, c b • (Pi.single b.1 (1 : ℝ) : Fin n → ℝ)) m.1 = 0 := by rw [hc]; rfl
      rw [Finset.sum_apply, Finset.sum_eq_single m (fun b _ hb ↦ by
          simp [show m.1 ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ m) h)] at hm; simpa using hm
  have hcard : n - 2 ≤ Fintype.card B := by
    by_cases hj0 : j = 0
    · subst hj0; rw [Fintype.card_subtype,
        show (Finset.univ.filter fun m : Fin n ↦ m ≠ 0 ∧ m ≠ 0) = Finset.univ.erase (0 : Fin n) by
          ext m; simp, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_fin]
      omega
    · rw [card_subtype_ne_zero_ne hj0]
  rw [Matrix.rank_eq_finrank_span_row]
  exact hcard.trans ((finrank_span_eq_card hli).symm.trans_le (Submodule.finrank_mono hle))
/-- Three-dimensional case of dimension reduction: `subrank ≤ 1 < 2`. -/
theorem subrank_primaryField_fin_three_le_one (τ lam : Fin 3 → ℝ) {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) (hdf : deriv f (x 0) = 0)
    (hτ : ∀ i : Fin 3, 1 < i.val → τ i = 0) :
    subrank (primaryField τ lam f) x ≤ 1 ∧ subrank (primaryField τ lam f) x < 2 :=
  let h := subrank_primaryField_le_sub_two (n := 3) le_rfl τ lam hf hdf hτ; ⟨h.1, h.2.1⟩
/-- Truncating to `Fin 2 → ℝ` with `τ 1 ≠ 0` and `lam 1 ≠ 0` restores `HasFullSubrankAt`. -/
theorem hasFullSubrankAt_primaryField_trunc_fin_two (τ lam : Fin 2 → ℝ) {f : ℝ → ℝ}
    {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (hdf : deriv f (x 0) = 0)
    (hτ1 : τ 1 ≠ 0) (hlam1 : lam 1 ≠ 0) : HasFullSubrankAt (primaryField τ lam f) x := by
  rw [hasFullSubrankAt_primaryField_iff τ lam hf hdf]
  intro i hi; have h1 : i = 1 := Fin.ext (by have := i.isLt; omega); subst h1; exact ⟨hτ1, hlam1⟩
/-- Planar counterexample showing `\tau_i ≠ 0` alone does not imply full subrank when
`\lambda_2 = 0`. -/
theorem primaryField_line547_lam_zero_counterexample :
    let τ : Fin 2 → ℝ := ![0, 1]; let lam : Fin 2 → ℝ := ![0, 0]; let f : ℝ → ℝ := fun t ↦ t ^ 2
    DifferentiableAt ℝ f 0 ∧ deriv f 0 = 0 ∧ (∀ i : Fin 2, i ≠ 0 → τ i ≠ 0) ∧
      ¬ HasFullSubrankAt (primaryField τ lam f) 0 := by
  intro τ lam f; have hf : DifferentiableAt ℝ f 0 := by fun_prop
  have hdf : deriv f 0 = 0 := by dsimp only [f]; rw [← iteratedDeriv_one, iteratedDeriv_pow]; simp
  refine ⟨hf, hdf, fun i hi ↦ ?_, fun hfull ↦ ((hasFullSubrankAt_primaryField_iff τ lam hf hdf).mp
    hfull 1 one_ne_zero).2 (by simp [lam])⟩
  have h1 : i = 1 := Fin.ext (by have := i.isLt; omega); subst h1; norm_num [τ]
/-- Four-dimensional primary-form counterexample with `\tau_2 ≠ 0`, `\tau_3 = \tau_4 = 0`, and
`\lambda_2, \lambda_3, \lambda_4 ≠ 0` whose subrank at `0` is `2` (`n - 2`) rather than `1`. -/
theorem primaryField_line548_dim_four_counterexample :
    let τ : Fin 4 → ℝ := ![0, 1, 0, 0]; let lam : Fin 4 → ℝ := ![0, 1, 1, 1]
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    DifferentiableAt ℝ f 0 ∧ deriv f 0 = 0 ∧ τ 1 ≠ 0 ∧ (∀ i : Fin 4, 1 < i.val → τ i = 0) ∧
      (∀ i : Fin 4, i ≠ 0 → lam i ≠ 0) ∧ subrank (primaryField τ lam f) 0 = 2 ∧
      subrank (primaryField τ lam f) 0 ≠ 1 := by
  intro τ lam f; have hf : DifferentiableAt ℝ f 0 := by fun_prop
  have hdf : deriv f 0 = 0 := by dsimp only [f]; rw [← iteratedDeriv_one, iteratedDeriv_pow]; simp
  have hτ : ∀ i : Fin 4, 1 < i.val → τ i = 0 := fun i hi ↦ by fin_cases i <;> simp_all [τ]
  have hlam : ∀ i : Fin 4, i ≠ 0 → lam i ≠ 0 := fun i hi ↦ by fin_cases i <;> simp_all [lam]
  have hsub := subrank_primaryField_eq_sub_two (by decide : 3 ≤ 4) τ lam (x := 0) hf hdf hτ hlam
  exact ⟨hf, hdf, by simp [τ], hτ, hlam, hsub, by omega⟩

end SubrankPrimary

/-! ### 3. Exact `\mathcal{B}` and `\mathcal{G}` determinant formulas -/

section ExactBG

/-- Single-step factor produced when replacing row `k` in a primary-form Jacobian. -/
def primaryProdFactor {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k = 0 then ∏ j : Fin n, (if j = 0 then 1 else lam j)
  else (-τ k) * ∏ j : Fin n, (if j = 0 ∨ j = k then 1 else lam j)
/-- Definitional equation for `Papers.arxiv_2310_14818.primaryProdFactor`. -/
theorem primaryProdFactor_def {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (k : Fin n) :
    primaryProdFactor τ lam k = if k = 0 then ∏ j : Fin n, (if j = 0 then 1 else lam j)
      else (-τ k) * ∏ j : Fin n, (if j = 0 ∨ j = k then 1 else lam j) := by rfl
/-- Evaluation formula for `Papers.arxiv_2310_14818.primaryProdFactor`. -/
@[simp, grind =] theorem primaryProdFactor_apply {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ)
    (k : Fin n) : primaryProdFactor τ lam k =
      if k = 0 then ∏ j : Fin n, (if j = 0 then 1 else lam j)
      else (-τ k) * ∏ j : Fin n, (if j = 0 ∨ j = k then 1 else lam j) := by rfl

private lemma det_unique_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (σ₀ : Equiv.Perm ι) (huniq : ∀ σ : Equiv.Perm ι, (∀ r : ι, A r (σ r) ≠ 0) → σ = σ₀) :
    A.det = (Equiv.Perm.sign σ₀ : ℤ) * ∏ r : ι, A r (σ₀ r) := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_eq_single σ₀ (fun σ _ hσ ↦ by
      have ⟨r, hr⟩ : ∃ r : ι, A r (σ r) = 0 := by
        by_contra hall; push Not at hall; exact hσ (huniq σ hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simpa [Matrix.transpose_apply] using hr),
        mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Matrix.transpose_apply]
private lemma det_primary_updateRow {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (d c : ℝ) (k : Fin n) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
      if i = 0 then (if j = 0 then d else τ j) else (if i = j then lam i else 0)
    (J.updateRow k (fun j ↦ if j = 0 then c else 0)).det = primaryProdFactor τ lam k * c := by
  intro J; let M := J.updateRow k (fun j ↦ if j = 0 then c else 0)
  have huniq : ∀ σ : Equiv.Perm (Fin n), (∀ i, M i (σ i) ≠ 0) → σ = Equiv.swap 0 k :=
    fun σ hσ ↦ by
      have hsk : σ k = 0 := by by_contra h; exact hσ k (by simp [M, h])
      have hsi {i : Fin n} (hi0 : i ≠ 0) (hik : i ≠ k) : σ i = i := by
        by_contra h; exact hσ i (by simp [M, J, hi0, hik, Ne.symm h])
      refine Equiv.ext fun i ↦ ?_; by_cases hik : i = k; · subst hik; simp [hsk]
      · by_cases hi0 : i = 0
        · subst hi0; rw [Equiv.swap_apply_left]; by_contra h0k
          have h00 : σ 0 ≠ 0 := fun h ↦ hik (σ.injective (h.trans hsk.symm))
          exact h00 (σ.injective (hsi h00 h0k))
        · rw [hsi hi0 hik, Equiv.swap_apply_of_ne_of_ne hi0 hik]
  rw [det_unique_perm M (Equiv.swap 0 k) huniq]; by_cases hk : k = 0
  · subst hk; simp only [Equiv.swap_self, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
      one_mul, Equiv.refl_apply, primaryProdFactor_apply, ↓reduceIte]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun j ↦ if j = 0 then (1 : ℝ) else
        lam j) (Finset.mem_univ (0 : Fin n)), show M 0 0 = c by simp [M], mul_comm c]
    simp only [↓reduceIte, one_mul]; exact congrArg (· * c) (Finset.prod_congr rfl fun j hj ↦ by
      simp [M, J, (Finset.mem_erase.mp hj).1])
  · have hk_m : k ∈ Finset.univ.erase (0 : Fin n) := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
    rw [Equiv.Perm.sign_swap (Ne.symm hk), Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, primaryProdFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)), ← Finset.mul_prod_erase _ _ hk_m,
      show M 0 (Equiv.swap 0 k 0) = τ k by simp [M, J, Ne.symm hk, hk],
      show M k (Equiv.swap 0 k k) = c by simp [M],
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun j ↦
        if j = 0 ∨ j = k then (1 : ℝ) else lam j) (Finset.mem_univ (0 : Fin n)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), one_mul,
      ← Finset.mul_prod_erase _ _ hk_m, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h),
      one_mul]
    have hrest : ∏ j ∈ (Finset.univ.erase (0 : Fin n)).erase k, M j (Equiv.swap 0 k j) =
        ∏ j ∈ (Finset.univ.erase (0 : Fin n)).erase k, if j = 0 ∨ j = k then 1 else lam j :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjk := (Finset.mem_erase.mp hj).1
        have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [M, J, Equiv.swap_apply_of_ne_of_ne hj0 hjk, hj0, hjk]
    rw [hrest]; ring

/-- Exact `\mathcal{B}_{m+1, K}` formula for `primaryField τ lam f` (`f` is `C^{m + 1}`). -/
theorem bDetSeq_primaryField {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ} :
    ∀ {m : ℕ}, ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f → ∀ (K : Fin m → Fin n) (x : Fin n → ℝ),
      bDetSeq (primaryField τ lam f) K x = (∏ t : Fin m, primaryProdFactor τ lam (K t)) *
        (∏ j : Fin n, if j = 0 then 1 else lam j) * iteratedDeriv (m + 1) f (x 0)
  | 0, hf, _, x => by
    rw [bDetSeq_zero, jacobianMap_primaryField τ lam
      (hf.differentiable (by norm_num)).differentiableAt, det_unique_perm _ 1 fun σ hσ ↦ by
        have hsi {i : Fin n} (hi : i ≠ 0) : σ i = i := by
          by_contra h; exact hσ i (by simp [hi, Ne.symm h])
        refine Equiv.ext fun i ↦ ?_; by_cases hi : i = 0
        · subst hi; rw [Equiv.Perm.coe_one, id_eq]; by_contra h0; exact h0 (σ.injective (hsi h0))
        · exact hsi hi]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun j ↦ if j = 0 then (1 : ℝ) else
        lam j) (Finset.mem_univ (0 : Fin n))]
    simp only [map_one, Units.val_one, Int.cast_one, Equiv.Perm.coe_one, id_eq, Matrix.of_apply,
      ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.zero_add,
      iteratedDeriv_one, mul_comm (deriv f (x 0))]
    exact congrArg (· * deriv f (x 0)) (Finset.prod_congr rfl fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1])
  | m + 1, hf, K, x => by
    have ih := bDetSeq_primaryField (n := n) τ lam (m := m)
      (hf.of_le (Nat.cast_le.mpr (Nat.le_succ _))) (Fin.init K)
    let C : ℝ := (∏ t : Fin m, primaryProdFactor τ lam (Fin.init K t)) *
      (∏ j : Fin n, if j = 0 then 1 else lam j)
    have hgrad : HasFDerivAt (bDetSeq (primaryField τ lam f) (Fin.init K))
        ((C * iteratedDeriv (m + 2) f (x 0)) • coordProj 0) x := by
      rw [show bDetSeq (primaryField τ lam f) (Fin.init K) =
          (fun t : ℝ ↦ C * iteratedDeriv (m + 1) f t) ∘ coordProj 0 from funext ih]
      exact (by rw [iteratedDeriv_succ (n := m + 1)]; exact (hf.differentiable_iteratedDeriv
        (m + 1) (by exact_mod_cast Nat.lt_succ_self _)).differentiableAt.hasDerivAt.const_mul C :
        HasDerivAt (fun t : ℝ ↦ C * iteratedDeriv (m + 1) f t)
          (C * iteratedDeriv (m + 2) f (x 0)) (x 0)).comp_hasFDerivAt x
        (coordProj (0 : Fin n)).hasFDerivAt
    rw [bDetSeq_succ_eq_updateRow,
      jacobianMap_primaryField τ lam (hf.differentiable (by norm_num)).differentiableAt,
      hgrad.fderiv, show (fun j : Fin n ↦ ((C * iteratedDeriv (m + 2) f (x 0)) • coordProj 0)
        (Pi.single j 1)) = fun j : Fin n ↦ if j = 0 then C * iteratedDeriv (m + 2) f (x 0) else 0
        from funext fun j ↦ by simp [coordProj_single, eq_comm], det_primary_updateRow]
    simp only [C]; rw [Fin.prod_univ_castSucc]; change _ =
      ((∏ t : Fin m, primaryProdFactor τ lam (Fin.init K t)) *
        primaryProdFactor τ lam (K (Fin.last m))) * _ * _; ring
/-- Exact `\mathcal{B}_r` formula:
`\mathcal{B}_r(x) = (\lambda_2 \cdots \lambda_n)^r f^{(r)}(x_1)` for `r ≥ 1`. -/
theorem bDet_primaryField {n : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hf : ContDiff ℝ (r : WithTop ℕ∞) f) (x : Fin n → ℝ) : bDet (primaryField τ lam f) r x =
      (∏ j : Fin n, if j = 0 then 1 else lam j) ^ r * iteratedDeriv r f (x 0) := by
  cases r with
  | zero => omega
  | succ m =>
    rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_primaryField τ lam hf]
    simp [primaryProdFactor_apply, pow_succ, mul_assoc]
private lemma prod_primaryProdFactor_pow {n m : ℕ} [NeZero n] (τ lam : Fin n → ℝ)
    (K : Fin m → Fin n) (w : Fin m → ℕ) (base : ℕ) :
    (∏ j : Fin n, if j = 0 then 1 else lam j) ^ base *
        ∏ t : Fin m, primaryProdFactor τ lam (K t) ^ w t =
      (-1 : ℝ) ^ (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ 0), w t) *
        ∏ j : Fin n, if j = 0 then 1 else
          lam j ^ (base + ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ j), w t) *
            τ j ^ (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t = j), w t) := by
  have hsplit (t : Fin m) : primaryProdFactor τ lam (K t) ^ w t =
      (if K t = 0 then 1 else (-1 : ℝ) ^ w t) * (if K t = 0 then 1 else τ (K t) ^ w t) *
      ∏ j : Fin n, (if j = 0 ∨ j = K t then 1 else lam j ^ w t) := by
    by_cases ht : K t = 0
    · simp only [primaryProdFactor_apply, ht, ↓reduceIte, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj]
    · simp only [primaryProdFactor_apply, ht, ↓reduceIte, mul_pow, ← Finset.prod_pow]
      rw [neg_eq_neg_one_mul, mul_pow]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j = 0 ∨ j = K t <;> simp [hj]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hsgn : (∏ t : Fin m, if K t = 0 then (1 : ℝ) else (-1) ^ w t) =
      (-1 : ℝ) ^ (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ 0), w t) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_pow_eq_pow_sum]
  have htau : (∏ t : Fin m, if K t = 0 then (1 : ℝ) else τ (K t) ^ w t) =
      ∏ j : Fin n, if j = 0 then 1 else
        τ j ^ (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t = j), w t) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := K) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j = 0
    · subst hj; exact Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    · rw [Finset.prod_congr rfl (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2, hj] :
          ∀ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t = j),
            (if K t = 0 then (1 : ℝ) else τ (K t) ^ w t) = τ j ^ w t),
        Finset.prod_pow_eq_pow_sum, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
  have hlam : (∏ j : Fin n, if j = 0 then 1 else lam j) ^ base *
      (∏ t : Fin m, ∏ j : Fin n, (if j = 0 ∨ j = K t then 1 else lam j ^ w t)) =
      ∏ j : Fin n, if j = 0 then 1 else
        lam j ^ (base + ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ j), w t) := by
    rw [Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j = 0; · subst hj; simp
    · simp only [hj, false_or, ↓reduceIte]; simp_rw [eq_comm (a := j)]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [show ∀ a b c d : ℝ, a * (b * c * d) = b * ((a * d) * c) from fun _ _ _ _ ↦ by ring,
    hsgn, hlam, htau, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj])
/-- Division-free numerator exponent form of `bDetSeq (primaryField τ lam f) K x`:
`0 ≤ q_j ≤ m` and `1 ≤ m + 1 - q_j`. -/
theorem bDetSeq_primaryField_eq_counts {n m : ℕ} [NeZero n] (τ lam : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) (K : Fin m → Fin n) (x : Fin n → ℝ) :
    let q : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun t : Fin m ↦ K t = j).card
    let s : ℕ := (Finset.univ.filter fun t : Fin m ↦ K t ≠ 0).card
    bDetSeq (primaryField τ lam f) K x =
      (-1 : ℝ) ^ s * (∏ j : Fin n, if j = 0 then 1 else lam j ^ (m + 1 - q j) * τ j ^ q j) *
        iteratedDeriv (m + 1) f (x 0) ∧ ∀ j : Fin n, q j ≤ m ∧ 1 ≤ m + 1 - q j := by
  intro q s; refine ⟨?_, fun j ↦ by
    have hq : q j ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
    exact ⟨hq, by omega⟩⟩
  rw [bDetSeq_primaryField τ lam hf K x, mul_comm (∏ t, _)]
  have hp := prod_primaryProdFactor_pow τ lam K (fun _ ↦ 1) 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one, pow_one] at hp; rw [hp]
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j = 0; · subst hj; simp
  · have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun t ↦ K t = j)
    simp only [Finset.card_fin, ← ne_eq] at hcard
    simp only [hj, ↓reduceIte, show 1 + (Finset.univ.filter fun t : Fin m ↦ K t ≠ j).card =
      m + 1 - q j by dsimp only [q]; omega]; rfl
private def cyclePerm (n m : ℕ) [NeZero n] : (k : ℕ) → k ≤ m → Equiv.Perm (Fin n ⊕ Fin (m + 1))
  | 0, _ => Equiv.swap (Sum.inl 0) (Sum.inr 0)
  | k + 1, _ => cyclePerm n m k (by omega) *
      Equiv.swap (Sum.inr ⟨k, by omega⟩) (Sum.inr ⟨k + 1, by omega⟩)
private lemma cyclePerm_sign (n m : ℕ) [NeZero n] :
    ∀ (k : ℕ) (hk : k ≤ m), ((Equiv.Perm.sign (cyclePerm n m k hk) : ℤ) : ℝ) = (-1 : ℝ) ^ (k + 1)
  | 0, _ => by rw [cyclePerm, Equiv.Perm.sign_swap Sum.inl_ne_inr]; norm_num
  | k + 1, _ => by
    rw [cyclePerm, map_mul, Units.val_mul, Int.cast_mul, cyclePerm_sign n m k (by omega),
      Equiv.Perm.sign_swap (by simp)]; norm_num [pow_succ]
private lemma cyclePerm_apply (n m : ℕ) [NeZero n] : ∀ (k : ℕ) (hk : k ≤ m)
    (r : Fin n ⊕ Fin (m + 1)), cyclePerm n m k hk r = match r with
      | Sum.inl i => if i = 0 then Sum.inr 0 else Sum.inl i
      | Sum.inr j => if hj : j.val < k then Sum.inr ⟨j.val + 1, by omega⟩
          else if j.val = k then Sum.inl 0 else Sum.inr j
  | 0, _, Sum.inl i => by by_cases hi : i = 0 <;> simp [cyclePerm, Equiv.swap_apply_def, hi]
  | 0, _, Sum.inr j => by
    by_cases hj : j.val = 0; · rw [show j = 0 from Fin.ext hj]; simp [cyclePerm]
    · simp [cyclePerm, Equiv.swap_apply_def, Fin.ext_iff, hj]
  | k + 1, _, Sum.inl i => by
    rw [cyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
      Sum.inl_ne_inr, cyclePerm_apply n m k (by omega)]
  | k + 1, _, Sum.inr j => by
    rw [cyclePerm, Equiv.Perm.mul_apply]; rcases lt_trichotomy j.val k with hlt | heq | hgt
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega), cyclePerm_apply n m k (by omega)]
      simp [hlt, Nat.lt_succ_of_lt hlt]
    · rw [show j = ⟨k, by omega⟩ from Fin.ext heq, Equiv.swap_apply_left,
        cyclePerm_apply n m k (by omega)]; simp
    · rcases eq_or_ne j.val (k + 1) with heq' | hne'
      · rw [show j = ⟨k + 1, by omega⟩ from Fin.ext heq', Equiv.swap_apply_right,
          cyclePerm_apply n m k (by omega)]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega), cyclePerm_apply n m k (by omega)]
        simp [show ¬j.val < k by omega, show j.val ≠ k by omega,
          show ¬j.val < k + 1 by omega, hne']
private lemma prod_fin_prefix_pow {M : Type*} [CommMonoid M] : ∀ (m : ℕ) (g : Fin m → M),
    (∏ j : Fin (m + 1), ∏ t : Fin j.val, g ⟨t.val, by omega⟩) = ∏ t : Fin m, g t ^ (m - t.val)
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.prod_univ_castSucc]
    have hlast : (∏ t : Fin (Fin.last (m + 1)).val, g ⟨t.val, by omega⟩) =
        (∏ t : Fin m, g t.castSucc) * g (Fin.last m) := by
      rw [Fintype.prod_equiv (finCongr (Fin.val_last (m + 1))) (fun t ↦ g ⟨t.val, by omega⟩)
        g fun _ ↦ rfl, Fin.prod_univ_castSucc]
    change (∏ j : Fin (m + 1), ∏ t : Fin j.val,
        (fun s : Fin m ↦ g s.castSucc) ⟨t.val, by omega⟩) *
      (∏ t : Fin (Fin.last (m + 1)).val, g ⟨t.val, by omega⟩) = _
    rw [prod_fin_prefix_pow m (fun s : Fin m ↦ g s.castSucc), hlast, Fin.prod_univ_castSucc,
      show m + 1 - (Fin.last m).val = 1 by simp, pow_one, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * g (Fin.last m)) (Finset.prod_congr rfl fun t _ ↦ by
      rw [Fin.val_castSucc, ← pow_succ, show m - t.val + 1 = m + 1 - t.val by omega])
private lemma sum_fin_sub_eq (m : ℕ) : ∑ t : Fin m, (m - t.val) = (m + 1) * m / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ m - k) m]
  have h : ∑ k ∈ Finset.range m, (m - k) = ∑ k ∈ Finset.range (m + 1), k := by
    induction m with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero, ← ih]
                   simp [Nat.succ_sub_succ_eq_sub]
  rw [h, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- Exact signed `\mathcal{G}_{m+1, K}` formula for `primaryParamField`. -/
theorem gDetSeq_primaryParamField {n m : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (K : Fin m → Fin n)
    (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDetSeq (primaryParamField (n := n) (r := m + 1) τ lam) K x α =
      (-1 : ℝ) ^ (m + 1) * (∏ j : Fin n, if j = 0 then 1 else lam j) ^ (m + 2) *
        (∏ t : Fin m, primaryProdFactor τ lam (K t) ^ (m - t.val)) *
        (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
  let F := primaryParamField (n := n) (r := m + 1) τ lam
  let z : Fin n ⊕ Fin (m + 1) → ℝ := Sum.elim x α; let J := jacobianMap (augSystem F K) z
  let L : ℝ := ∏ j : Fin n, if j = 0 then 1 else lam j
  let C : Fin (m + 1) → ℝ := fun j ↦
    (∏ t : Fin j.val, primaryProdFactor τ lam (K ⟨t.val, by omega⟩)) * L
  have haug_diff : DifferentiableAt ℝ (augSystem F K) z := differentiableAt_augSystem
    ((contDiff_primaryParamField τ lam).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  let dir (c : Fin n ⊕ Fin (m + 1)) (t : ℝ) : Fin n ⊕ Fin (m + 1) → ℝ := z + t • Pi.single c 1
  have hJ_aff (r c) (a b : ℝ) (h : ∀ t, augSystem F K (dir c t) r = a + b * t) : J r c = b := by
    have hdir : HasDerivAt (dir c) (Pi.single c 1) 0 := by
      simpa only [id_eq, zero_smul, add_zero, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single c (1 : ℝ) : Fin n ⊕ Fin (m + 1) → ℝ)).const_add z
    have hd := ((differentiableAt_pi.mp haug_diff) r).hasFDerivAt.comp_hasDerivAt_of_eq 0 hdir
      (by simp [dir])
    rw [show J = jacobianMap (augSystem F K) z from rfl, jacobianMap_apply, ← hd.deriv,
      show (fun x ↦ augSystem F K x r) ∘ dir c = fun t ↦ a + b * t from funext h]; simp
  have hJ_inl0_inr0 : J (Sum.inl 0) (Sum.inr 0) = 1 :=
    hJ_aff _ _ (augSystem F K z (Sum.inl 0)) 1 fun t ↦ by
      simp only [augSystem_apply_inl, F, primaryParamField_apply, ↓reduceIte, Function.comp_def,
        dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, reduceCtorEq,
        Sum.inr.injEq, z, Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, mul_ite, mul_one]
      have hs : ∑ k : Fin (m + 1), (α k + if k = 0 then t else 0) * x 0 ^ k.val =
          (∑ k : Fin (m + 1), α k * x 0 ^ k.val) + t := by
        simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun b _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      rw [hs]; ring
  have hJ_inl_ne {i : Fin n} (hi : i ≠ 0) (c : Fin n ⊕ Fin (m + 1)) :
      J (Sum.inl i) c = if c = Sum.inl i then lam i else 0 :=
    hJ_aff _ _ (lam i * x i) (if c = Sum.inl i then lam i else 0) fun t ↦ by
      by_cases hci : c = Sum.inl i <;> simp [augSystem_apply_inl, F, primaryParamField_apply, hi,
        dir, z, hci, eq_comm]; ring
  have haug_inr (p : Fin n ⊕ Fin (m + 1) → ℝ) (j : Fin (m + 1)) : augSystem F K p (Sum.inr j) =
      C j * iteratedDeriv (j.val + 1) (fun u ↦ primaryScalar (m + 1) u (p ∘ Sum.inr))
        (p (Sum.inl 0)) := by
    rw [augSystem_apply_inr, paramSlice_primaryParamField]
    exact bDetSeq_primaryField τ lam ((contDiff_primaryScalar (m + 1) _).of_le
      (WithTop.coe_le_coe.mpr le_top)) _ (p ∘ Sum.inl)
  have hJ_inr_inl_ne (j : Fin (m + 1)) {i : Fin n} (hi : i ≠ 0) : J (Sum.inr j) (Sum.inl i) = 0 :=
    hJ_aff _ _ (augSystem F K z (Sum.inr j)) 0 fun t ↦ by
      rw [haug_inr, haug_inr, show dir (Sum.inl i) t (Sum.inl 0) = z (Sum.inl 0) by
        simp [dir, hi.symm], show dir (Sum.inl i) t ∘ Sum.inr = z ∘ Sum.inr by ext k; simp [dir]]
      ring
  have hJ_inr_inr (j b : Fin (m + 1)) : J (Sum.inr j) (Sum.inr b) =
      C j * ((b.val.descFactorial (j.val + 1) : ℝ) * x 0 ^ (b.val - (j.val + 1))) :=
    hJ_aff _ _ (augSystem F K z (Sum.inr j)) _ fun t ↦ by
      rw [haug_inr, haug_inr, show dir (Sum.inr b) t (Sum.inl 0) = x 0 by simp [dir, z],
        show dir (Sum.inr b) t ∘ Sum.inr = fun a ↦ α a + if a = b then t else 0 by
          ext a; by_cases ha : a = b <;> simp [dir, ha, z],
        iteratedDeriv_primaryScalar, iteratedDeriv_primaryScalar,
        show z (Sum.inl 0) = x 0 from rfl, show z ∘ Sum.inr = α from rfl]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin (m + 1), (if a = b then t else 0) *
          ((a.val.descFactorial (j.val + 1) : ℝ) * x 0 ^ (a.val - (j.val + 1)))) =
          t * ((b.val.descFactorial (j.val + 1) : ℝ) * x 0 ^ (b.val - (j.val + 1))) := by
        rw [Finset.sum_eq_single b (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      rw [h1]; ring
  have hJ_last_inl0 :
      J (Sum.inr (Fin.last m)) (Sum.inl 0) = C (Fin.last m) * ((m + 2).factorial) :=
    hJ_aff _ _ (C (Fin.last m) * ((m + 2).factorial : ℝ) * x 0) _ fun t ↦ by
      rw [haug_inr, Fin.val_last, iteratedDeriv_r_primaryScalar,
        show dir (Sum.inl 0) t (Sum.inl 0) = x 0 + t by simp [dir, z],
        show m + 1 + 1 = m + 2 from rfl]; ring
  let σ₀ := cyclePerm n m m le_rfl
  have huniq : ∀ σ : Equiv.Perm (Fin n ⊕ Fin (m + 1)), (∀ r, J r (σ r) ≠ 0) → σ = σ₀ :=
    fun σ hσ ↦ by
      have hinl_ne {i : Fin n} (hi : i ≠ 0) : σ (Sum.inl i) = Sum.inl i := by
        by_contra hne
        exact hσ _ (by rw [hJ_inl_ne hi, ite_eq_right_iff.mpr fun h ↦ absurd h hne])
      have hlast : σ (Sum.inr (Fin.last m)) = Sum.inl 0 := by
        rcases hσv : σ (Sum.inr (Fin.last m)) with i | b
        · by_cases hi : i = 0; exacts [hi ▸ rfl, absurd (by rw [hσv, hJ_inr_inl_ne _ hi]) (hσ _)]
        · exact absurd (by rw [hσv, hJ_inr_inr, Nat.descFactorial_eq_zero_iff_lt.mpr
            (by rw [Fin.val_last]; exact b.isLt)]; simp) (hσ _)
      have hinl0 : σ (Sum.inl 0) = Sum.inr 0 := by
        obtain ⟨r, hr⟩ := σ.surjective (Sum.inr (0 : Fin (m + 1))); rcases r with i | j
        · by_cases hi : i = 0; exacts [hi ▸ hr, absurd (hr ▸ hinl_ne hi) Sum.inr_ne_inl]
        · exact absurd (by rw [hr, hJ_inr_inr,
            Nat.descFactorial_eq_zero_iff_lt.mpr (by simp)]; simp) (hσ _)
      have hinr_lt : ∀ d j (hj : j < m), m - j ≤ d →
          σ (Sum.inr ⟨j, by omega⟩) = Sum.inr ⟨j + 1, by omega⟩ := by
        intro d; induction d with
        | zero => intro j hj hd; omega
        | succ d ih =>
          intro j hj hd; rcases hσv : σ (Sum.inr ⟨j, by omega⟩) with i | b
          · by_cases hi : i = 0
            · subst hi; have := σ.injective (hσv.trans hlast.symm)
              simp only [Sum.inr.injEq, Fin.ext_iff, Fin.val_last] at this; omega
            · exact absurd (by rw [hσv, hJ_inr_inl_ne _ hi]) (hσ _)
          · have hge : j + 1 ≤ b.val := by
              by_contra hlt; exact absurd (by rw [hσv, hJ_inr_inr,
                Nat.descFactorial_eq_zero_iff_lt.mpr (by simp; omega)]; simp) (hσ _)
            by_cases hbe : b.val = j + 1; · exact congrArg Sum.inr (Fin.ext hbe)
            · have ih_b := ih (b.val - 1) (by omega) (by omega)
              rw [show (⟨b.val - 1 + 1, by omega⟩ : Fin (m + 1)) = b from
                Fin.ext (by dsimp only; omega)] at ih_b
              have := σ.injective (hσv.trans ih_b.symm)
              simp only [Sum.inr.injEq, Fin.ext_iff] at this; omega
      refine Equiv.ext fun r ↦ ?_; rcases r with i | j
      · rw [show σ₀ (Sum.inl i) = if i = 0 then Sum.inr 0 else Sum.inl i from cyclePerm_apply ..]
        by_cases hi : i = 0; exacts [by subst hi; simpa using hinl0, by simp [hi, hinl_ne hi]]
      · by_cases hj : j.val < m
        · rw [show σ₀ (Sum.inr j) = _ from cyclePerm_apply ..]
          simp only [hj, ↓reduceDIte]; exact hinr_lt (m - j.val) j.val hj le_rfl
        · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega), hlast,
            show σ₀ (Sum.inr (Fin.last m)) = _ from cyclePerm_apply ..]; simp
  rw [gDetSeq_apply, show jacobianMap (augSystem (primaryParamField τ lam) K) (Sum.elim x α) = J
    from rfl, det_unique_perm J σ₀ huniq, cyclePerm_sign, Fintype.prod_sum_type]
  have hprod_inl : (∏ i : Fin n, J (Sum.inl i) (σ₀ (Sum.inl i))) = L := by
    dsimp only [L]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n)),
      show σ₀ (Sum.inl 0) = Sum.inr 0 by simp [σ₀, cyclePerm_apply], hJ_inl0_inr0,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_; have hi0 := (Finset.mem_erase.mp hi).1
    rw [show σ₀ (Sum.inl i) = Sum.inl i by simp [σ₀, cyclePerm_apply, hi0], hJ_inl_ne hi0,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
  have hprod_inr : (∏ j : Fin (m + 1), J (Sum.inr j) (σ₀ (Sum.inr j))) =
      (∏ j : Fin m, C j.castSucc * ((j.val + 1).factorial : ℝ)) *
        (C (Fin.last m) * ((m + 2).factorial : ℝ)) := by
    rw [Fin.prod_univ_castSucc,
      show σ₀ (Sum.inr (Fin.last m)) = Sum.inl 0 by simp [σ₀, cyclePerm_apply], hJ_last_inl0]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ by
      rw [show σ₀ (Sum.inr j.castSucc) = Sum.inr ⟨j.val + 1, by omega⟩ by
          simp [σ₀, cyclePerm_apply, j.isLt],
        hJ_inr_inr, Fin.val_castSucc, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self])
  have hfac : (∏ j : Fin m, ((j.val + 1).factorial : ℝ)) =
      (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k ↦ (k + 1).factorial) m,
      Finset.prod_range_succ', Nat.factorial_zero, mul_one]
  have hC : (∏ j : Fin m, C j.castSucc) * C (Fin.last m) =
      L ^ (m + 1) * ∏ t : Fin m, primaryProdFactor τ lam (K t) ^ (m - t.val) := by
    rw [← Fin.prod_univ_castSucc C]; simp only [C, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, prod_fin_prefix_pow m fun t ↦ primaryProdFactor τ lam (K t), mul_comm]
  rw [hprod_inl, hprod_inr, Finset.prod_mul_distrib,
    show ∀ a b c d e : ℝ, a * (b * c * (d * e)) = a * (b * d) * c * e
      from fun _ _ _ _ _ ↦ by ring, hC, hfac]; ring
/-- Division-free numerator exponent form of `gDetSeq (primaryParamField τ lam) K x α`. -/
theorem gDetSeq_primaryParamField_eq_counts {n m : ℕ} [NeZero n] (τ lam : Fin n → ℝ)
    (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    let tExp : Fin n → ℕ := fun j ↦
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t = j), (m - t.val)
    let sExp : Fin n → ℕ := fun j ↦
      (m + 2) + ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ j), (m - t.val)
    let sgnExp : ℕ := (m + 1) + ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ K t ≠ 0), (m - t.val)
    (gDetSeq (primaryParamField (n := n) (r := m + 1) τ lam) K x α = (-1 : ℝ) ^ sgnExp *
      (∏ j : Fin n, if j = 0 then 1 else lam j ^ sExp j * τ j ^ tExp j) *
      (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) * ((m + 2).factorial : ℝ)) ∧
    (∀ j : Fin n, tExp j ≤ (m + 1) * m / 2 ∧ m + 2 ≤ sExp j) ∧
    (gDetSeq (primaryParamField (n := n) (r := m + 1) τ lam) K x α ≠ 0 ↔
      (∀ j : Fin n, j ≠ 0 → lam j ≠ 0) ∧ (∀ t : Fin m, K t ≠ 0 → τ (K t) ≠ 0)) := by
  intro tExp sExp sgnExp
  have hformula : gDetSeq (primaryParamField (n := n) (r := m + 1) τ lam) K x α =
      (-1 : ℝ) ^ sgnExp * (∏ j : Fin n, if j = 0 then 1 else lam j ^ sExp j * τ j ^ tExp j) *
        (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
    rw [gDetSeq_primaryParamField, mul_assoc ((-1 : ℝ) ^ (m + 1)),
      prod_primaryProdFactor_pow τ lam K (fun t ↦ m - t.val) (m + 2),
      ← mul_assoc ((-1 : ℝ) ^ (m + 1)), ← pow_add]
  refine ⟨hformula, fun j ↦ ⟨(Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
    (le_of_eq (sum_fin_sub_eq m)), Nat.le_add_right _ _⟩, ?_⟩; rw [hformula]
  have hfac1 : (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.factorial_ne_zero k)
  have hfac2 : ((m + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 2)
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  refine ⟨fun ⟨⟨⟨_, hall⟩, _⟩, _⟩ ↦ ⟨fun j hj ↦ ?_, fun t ht ↦ ?_⟩,
    fun ⟨hlam, hτ⟩ ↦ ⟨⟨⟨pow_ne_zero _ (by norm_num), fun j ↦ ?_⟩, hfac1⟩, hfac2⟩⟩
  · have h := hall j; rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hj)] at h
    have hs_ne : sExp j ≠ 0 := by dsimp only [sExp]; omega
    exact fun h0 ↦ left_ne_zero_of_mul h (by simp [h0, hs_ne])
  · have h := hall (K t); rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ht)] at h
    have ht_pos : 0 < tExp (K t) := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩, by omega⟩
    exact fun h0 ↦ right_ne_zero_of_mul h (by simp [h0, Nat.ne_of_gt ht_pos])
  · by_cases hj : j = 0; · simp [hj]
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hj)]
      refine mul_ne_zero (pow_ne_zero _ (hlam j hj)) ?_
      by_cases ht : ∃ t : Fin m, K t = j; · obtain ⟨t, rfl⟩ := ht; exact pow_ne_zero _ (hτ t hj)
      · dsimp only [tExp]
        rw [Finset.sum_eq_zero fun t hm ↦ absurd (Finset.mem_filter.mp hm).2 (not_exists.mp ht t),
          pow_zero]; exact one_ne_zero
/-- Exact signed `\mathcal{G}_r` formula for `primaryParamField`:
for `r = m + 1`, the exponent of `\lambda_2 \cdots \lambda_n` is `(m + 1)(m + 2)/2 + 1`. -/
theorem gDet_primaryParamField {n m : ℕ} [NeZero n] (τ lam : Fin n → ℝ) (x : Fin n → ℝ)
    (α : Fin (m + 1) → ℝ) : gDet (primaryParamField (n := n) (r := m + 1) τ lam) x α =
      (-1 : ℝ) ^ (m + 1) *
        (∏ j : Fin n, if j = 0 then 1 else lam j) ^ ((m + 1) * (m + 2) / 2 + 1) *
        (((Finset.range (m + 1)).prod Nat.factorial : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
  rw [gDet_def, gDetSeq_primaryParamField]
  simp only [primaryProdFactor_apply, ↓reduceIte, Finset.prod_pow_eq_pow_sum, sum_fin_sub_eq]
  rw [mul_assoc ((-1 : ℝ) ^ (m + 1)), ← pow_add,
    show (m + 2) + (m + 1) * m / 2 = (m + 1) * (m + 2) / 2 + 1 by
      have : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
      omega]
/-- Uniqueness of the underlying catastrophe of `primaryParamField` (`r ≥ 1`,
`∀ i ≠ 0, lam i ≠ 0`). -/
theorem isUnderlyingCatastropheAt_primaryParamField_iff {n r : ℕ} [NeZero n] (hr : 1 ≤ r)
    (τ lam : Fin n → ℝ) (hlam : ∀ i : Fin n, i ≠ 0 → lam i ≠ 0) (x : Fin n → ℝ) (α : Fin r → ℝ) :
    IsUnderlyingCatastropheAt (primaryParamField (n := n) (r := r) τ lam) x α ↔
      x = 0 ∧ α = 0 := by
  rw [isUnderlyingCatastropheAt_iff]; constructor
  · rintro ⟨hF, hB⟩
    have hxj (j : Fin n) (hj : j ≠ 0) : x j = 0 := by
      have hj0 := congrFun hF j; simp only [primaryParamField_apply, hj, ↓reduceIte,
        Pi.zero_apply] at hj0; exact (mul_eq_zero.mp hj0).resolve_left (hlam j hj)
    have hL : (∏ j : Fin n, if j = 0 then (1 : ℝ) else lam j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, hlam]
    have hB_eq (i) (hi1 : 1 ≤ i) (hir : i ≤ r) :
        iteratedDeriv i (fun t ↦ primaryScalar r t α) (x 0) = 0 := by
      have hbi := hB i hi1 hir; rw [paramSlice_primaryParamField, bDet_primaryField τ lam hi1
        ((contDiff_primaryScalar r α).of_le (WithTop.coe_le_coe.mpr le_top))] at hbi
      exact (mul_eq_zero.mp hbi).resolve_left (pow_ne_zero i hL)
    have hx0 : x 0 = 0 := by
      have hbr := hB_eq r hr le_rfl; rw [iteratedDeriv_r_primaryScalar] at hbr
      exact (mul_eq_zero.mp hbr).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hx : x = 0 := funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj, hx0, hxj]
    refine ⟨hx, funext fun k ↦ ?_⟩; by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, hr⟩ from Fin.ext hk0]; have hf0 := congrFun hF 0
      rw [primaryParamField_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hx] at hf0
      simp only [Pi.zero_apply, mul_zero, ite_self, Finset.sum_const_zero, add_zero] at hf0
      rw [← primaryScalar_def, primaryScalar_zero_left] at hf0
      split_ifs at hf0 with hr'; exacts [hf0, absurd hr hr']
    · have hbk := hB_eq k.val (Nat.pos_of_ne_zero hk0) (Nat.le_of_lt k.isLt)
      rw [hx0, iteratedDeriv_lt_primaryScalar_zero k.isLt] at hbk
      exact (mul_eq_zero.mp hbk).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · rintro ⟨rfl, rfl⟩; refine ⟨funext fun j ↦ ?_, fun i hi1 hir ↦ ?_⟩
    · by_cases hj : j = 0 <;> simp [primaryParamField_apply, hj]
    · rw [paramSlice_primaryParamField, bDet_primaryField τ lam hi1
        ((contDiff_primaryScalar r 0).of_le (WithTop.coe_le_coe.mpr le_top)), Pi.zero_apply]
      rcases eq_or_lt_of_le hir with rfl | hilt
      · rw [iteratedDeriv_r_primaryScalar, mul_zero, mul_zero]
      · rw [iteratedDeriv_lt_primaryScalar_zero hilt, Pi.zero_apply, mul_zero, mul_zero]
/-- Full underlying catastrophe characterization for `primaryParamField`. -/
theorem isFullUnderlyingCatastropheAt_primaryParamField_iff {n m : ℕ} [NeZero n]
    (τ lam : Fin n → ℝ) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    IsFullUnderlyingCatastropheAt (primaryParamField (n := n) (r := m + 1) τ lam) x α ↔
      x = 0 ∧ α = 0 ∧ (∀ i : Fin n, i ≠ 0 → lam i ≠ 0) ∧
        (1 ≤ m → ∀ i : Fin n, i ≠ 0 → τ i ≠ 0) := by
  rw [isFullUnderlyingCatastropheAt_iff]; constructor
  · rintro ⟨hcat, hg⟩
    have hlam := ((gDetSeq_primaryParamField_eq_counts τ lam (fun _ ↦ (0 : Fin n)) x α).2.2.mp
      (hg (fun _ ↦ 0))).1
    have hxα := (isUnderlyingCatastropheAt_primaryParamField_iff (Nat.succ_pos m)
      τ lam hlam x α).mp hcat
    exact ⟨hxα.1, hxα.2, hlam, fun hm i hi ↦ ((gDetSeq_primaryParamField_eq_counts τ lam
      (fun _ : Fin m ↦ i) x α).2.2.mp (hg (fun _ ↦ i))).2 ⟨0, hm⟩ hi⟩
  · rintro ⟨hx, hα, hlam, hτ⟩
    refine ⟨(isUnderlyingCatastropheAt_primaryParamField_iff (Nat.succ_pos m)
      τ lam hlam x α).mpr ⟨hx, hα⟩, fun K ↦ ?_⟩
    rw [(gDetSeq_primaryParamField_eq_counts τ lam K x α).2.2]
    exact ⟨hlam, fun t ht ↦ hτ (by have := t.isLt; omega) (K t) ht⟩

private lemma zpow_two_ne_of_nonpos {q : ℤ} (hq : q ≤ 0) {c : ℝ} (hc : 1 < c) :
    (2 : ℝ) ^ q ≠ c := fun hz ↦ by
  let k : ℕ := (-q).toNat; rw [show q = -(k : ℤ) by omega, zpow_neg, zpow_natCast] at hz
  have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 := inv_mul_cancel₀ (pow_ne_zero k two_ne_zero)
  nlinarith
/-- Planar `r = 2` counterexample showing no constant `c₁` satisfies
`\mathcal{G}_2 = c₁ \lambda_2^{2+1} f^{(2+1)}(0)` across nonzero `\lambda_2`. -/
theorem primaryBG_gDet_exponent_counterexample :
    ¬ ∃ c₁ : ℝ, ∀ l : ℝ, l ≠ 0 → gDet (primaryParamField (n := 2) (r := 2) ![0, 1] ![0, l]) 0 0 =
      c₁ * l ^ (2 + 1) * iteratedDeriv (2 + 1) (fun t ↦ primaryScalar 2 t 0) 0 := by
  rintro ⟨c₁, hc⟩; have h1 := hc 1 one_ne_zero; have h2 := hc 2 two_ne_zero
  have hr2 : (Finset.range 2).prod Nat.factorial = 1 := rfl; have hf3 : Nat.factorial 3 = 6 := rfl
  rw [gDet_primaryParamField (n := 2) (m := 1), iteratedDeriv_succ_primaryScalar,
    Fin.prod_univ_two, hr2] at h1 h2; norm_num [hf3] at h1 h2; linarith
/-- Planar `r = 2` counterexample refuting `q_2 ≤ 0` in the ratio
`\mathcal{B}_{2, 2} / \mathcal{B}_2` across `\tau_2 > 0`. -/
theorem primaryBG_bDetSeq_exponent_counterexample :
    ¬ ∃ (c₂ : ℝ) (p₂ q₂ : ℤ), q₂ ≤ 0 ∧ ∀ t : ℝ, 0 < t →
      bDetSeq (primaryField (n := 2) ![0, t] ![0, 1] (fun s ↦ s ^ 3)) ![1] ![1, 0] =
        c₂ * (1 : ℝ) ^ p₂ * t ^ q₂ *
          bDet (primaryField (n := 2) ![0, t] ![0, 1] (fun s ↦ s ^ 3)) 2 ![1, 0] := by
  rintro ⟨c₂, p₂, q₂, hq₂, hc⟩
  have hf : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun s : ℝ ↦ s ^ 3) := by fun_prop
  have hd : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3) 1 = 6 := by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have heval (t : ℝ) :
      bDetSeq (primaryField (n := 2) ![0, t] ![0, 1] (fun s ↦ s ^ 3)) ![1] ![1, 0] = -6 * t ∧
        bDet (primaryField (n := 2) ![0, t] ![0, 1] (fun s ↦ s ^ 3)) 2 ![1, 0] = 6 := by
    rw [bDetSeq_primaryField (m := 1) ![0, t] ![0, 1] hf,
      bDet_primaryField (r := 2) ![0, t] ![0, 1] (by decide) hf]
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd, primaryProdFactor_apply, one_ne_zero, ↓reduceIte, true_or, or_true, mul_one]
    constructor <;> ring
  have h1 := hc 1 zero_lt_one; rw [(heval 1).1, (heval 1).2] at h1
  have h2 := hc 2 zero_lt_two; rw [(heval 2).1, (heval 2).2] at h2
  simp only [one_zpow, mul_one] at h1 h2; have hc₂ : c₂ = -1 := by linarith
  exact zpow_two_ne_of_nonpos hq₂ one_lt_two (by rw [hc₂] at h2; linarith)
/-- Planar `r = 4` counterexample at `K = (2, 2, 2)` refuting both `-r - 1 ≤ s_2` and `t_2 ≤ 0`
in `\mathcal{G}_{4, K} = c₃ \lambda_2^{s_2} \tau_2^{t_2} \mathcal{G}_4`. -/
theorem primaryBG_gDetSeq_exponent_counterexample :
    ¬ ∃ (c₃ : ℝ) (s₂ t₂ : ℤ), (-((4 : ℤ) + 1) ≤ s₂ ∨ t₂ ≤ 0) ∧ ∀ l t : ℝ, 0 < l → 0 < t →
      gDetSeq (primaryParamField (n := 2) (r := 4) ![0, t] ![0, l]) ![1, 1, 1] 0 0 =
        c₃ * l ^ s₂ * t ^ t₂ *
          gDet (primaryParamField (n := 2) (r := 4) ![0, t] ![0, l]) 0 0 := by
  rintro ⟨c₃, s₂, t₂, hst, hc⟩
  have hK : (![1, 1, 1] : Fin 3 → Fin 2) = fun _ ↦ 1 := funext fun a ↦ by fin_cases a <;> rfl
  have hr4 : (Finset.range 4).prod Nat.factorial = 12 := rfl
  have hf5 : Nat.factorial 5 = 120 := rfl
  have heval (l t : ℝ) :
      gDetSeq (primaryParamField (n := 2) (r := 4) ![0, t] ![0, l]) ![1, 1, 1] 0 0 =
        1440 * l ^ 5 * t ^ 6 ∧
      gDet (primaryParamField (n := 2) (r := 4) ![0, t] ![0, l]) 0 0 = 1440 * l ^ 11 := by
    rw [hK, gDetSeq_primaryParamField (n := 2) (m := 3), gDet_primaryParamField (n := 2) (m := 3),
      hr4]
    simp only [Fin.prod_univ_three, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, primaryProdFactor_apply, one_ne_zero, ↓reduceIte,
      true_or, or_true, mul_one, one_mul, Nat.reduceAdd, hf5]
    constructor <;> ring
  have h11 := hc 1 1 zero_lt_one zero_lt_one; rw [(heval 1 1).1, (heval 1 1).2] at h11
  simp only [one_zpow, one_pow, mul_one] at h11; have hc₃ : c₃ = 1 := by linarith
  rcases hst with hs₂ | ht₂
  · have h21 := hc 2 1 zero_lt_two zero_lt_one; rw [(heval 2 1).1, (heval 2 1).2, hc₃] at h21
    simp only [one_zpow, one_pow, mul_one, one_mul] at h21
    have hz : (2 : ℝ) ^ s₂ = 1 / 64 := by norm_num at h21 ⊢; linarith
    let k : ℕ := (s₂ + 5).toNat
    have hsk : (2 : ℝ) ^ (k : ℤ) = (2 : ℝ) ^ s₂ * (2 : ℝ) ^ (5 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero, show s₂ + 5 = (k : ℤ) by omega]
    rw [zpow_natCast, hz] at hsk; have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    norm_num at hsk; linarith
  · have h12 := hc 1 2 zero_lt_one zero_lt_two; rw [(heval 1 2).1, (heval 1 2).2, hc₃] at h12
    simp only [one_zpow, one_pow, mul_one, one_mul] at h12
    exact zpow_two_ne_of_nonpos ht₂ (by norm_num : (1 : ℝ) < 64) (by norm_num at h12 ⊢; linarith)

end ExactBG
end Papers.arxiv_2310_14818
