module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v2), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2302_09413.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Ellipsoidal Approximations of Reachable and Observable Sets (`arXiv:2302.09413v2`)

Formalization of Section 2.2 (Theorems 1–4 and Lemma 1) of Alexey Peregudin and Igor Furtat,
*New Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances*
(`arXiv:2302.09413v2`, `main.tex`).

## Main declarations

- **Ellipsoidal reachability and observability approximations**:
  - `Papers.arxiv_2302_09413.easilyReachableSet_top_subset_outerEllipsoid`
  - `Papers.arxiv_2302_09413.innerEllipsoid_subset_hardlyObservableSet_one`
  - `Papers.arxiv_2302_09413.posSemidef_sub_exp_transpose_mul_C_mul_exp` (`\label{lemma:1}` (i))
  - `Papers.arxiv_2302_09413.posSemidef_sub_exp_mul_B_mul_exp_transpose` (`\label{lemma:1}` (ii))
  - `Papers.arxiv_2302_09413.innerEllipsoid_subset_hardlyObservableSet_top`
  - `Papers.arxiv_2302_09413.easilyReachableSet_one_subset_outerEllipsoid`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v2`), Section 2.2
(lines 209–292) and Appendix A.1 (lines 1124–1203):
- `\label{thm:Pinf}`: `Papers.arxiv_2302_09413.easilyReachableSet_top_subset_outerEllipsoid`.
- `\label{thm:Q1}`: `Papers.arxiv_2302_09413.innerEllipsoid_subset_hardlyObservableSet_one`.
- `\label{lemma:1}`: `Papers.arxiv_2302_09413.posSemidef_sub_exp_transpose_mul_C_mul_exp`,
  `Papers.arxiv_2302_09413.posSemidef_sub_exp_mul_B_mul_exp_transpose`.
- `\label{thm:Qinf}`: `Papers.arxiv_2302_09413.innerEllipsoid_subset_hardlyObservableSet_top`.
- `\label{thm:P1}`: `Papers.arxiv_2302_09413.easilyReachableSet_one_subset_outerEllipsoid`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open MeasureTheory Set Filter
open scoped ENNReal Matrix InnerProductSpace

/-! ### 1. Matrix-Exponential and Calculus Helpers -/

section Helpers

variable {n m k : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_mat (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  open scoped Matrix.Norms.L2Operator in
  have hc : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  open scoped Matrix.Norms.L2Operator in
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).comp hc

private lemma continuous_exp_smul_mulVec (A : Matrix n n ℝ) (v : n → ℝ) :
    Continuous fun t : ℝ ↦
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A) *ᵥ v) :=
  (continuous_exp_smul_mat A).matrix_mulVec continuous_const

private lemma quadForm_hasDerivAt_exp_smul (A P : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦
        open scoped Matrix.Norms.L2Operator in
        v ⬝ᵥ ((NormedSpace.exp (r • A) * P * NormedSpace.exp (r • Aᵀ)) *ᵥ v))
      (open scoped Matrix.Norms.L2Operator in
        v ⬝ᵥ ((NormedSpace.exp (t • A) * (A * P + P * Aᵀ) * NormedSpace.exp (t • Aᵀ)) *ᵥ v))
      t := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
  exact L.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose' A P t)

private lemma weighted_quadForm_hasDerivAt (A P : Matrix n n ℝ) (α : ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦
        open scoped Matrix.Norms.L2Operator in
        Real.exp (α * r) *
          (v ⬝ᵥ ((NormedSpace.exp (r • A) * P * NormedSpace.exp (r • Aᵀ)) *ᵥ v)))
      (open scoped Matrix.Norms.L2Operator in
        Real.exp (α * t) *
          (v ⬝ᵥ ((NormedSpace.exp (t • A) * (A * P + P * Aᵀ + α • P) *
            NormedSpace.exp (t • Aᵀ)) *ᵥ v)))
      t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * t) * α) t := by
    have hmul : HasDerivAt (fun r : ℝ ↦ α * r) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    simpa [mul_comm] using hmul.exp
  have h2 := quadForm_hasDerivAt_exp_smul A P v t
  refine (h1.mul h2).congr_deriv ?_
  open scoped Matrix.Norms.L2Operator in
  have hlin :
      v ⬝ᵥ ((NormedSpace.exp (t • A) * (A * P + P * Aᵀ + α • P) *
        NormedSpace.exp (t • Aᵀ)) *ᵥ v) =
      v ⬝ᵥ ((NormedSpace.exp (t • A) * (A * P + P * Aᵀ) * NormedSpace.exp (t • Aᵀ)) *ᵥ v) +
        α * (v ⬝ᵥ ((NormedSpace.exp (t • A) * P * NormedSpace.exp (t • Aᵀ)) *ᵥ v)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hlin]
  ring

private lemma quadForm_exp_B_mul_transpose [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (v : n → ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      v ⬝ᵥ ((NormedSpace.exp (r • A) * (B * Bᵀ) * NormedSpace.exp (r • Aᵀ)) *ᵥ v)) =
      (open scoped Matrix.Norms.L2Operator in
        euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [euclideanNorm_sq]
  calc v ⬝ᵥ ((NormedSpace.exp (r • A) * (B * Bᵀ) * NormedSpace.exp (r • Aᵀ)) *ᵥ v)
      = v ⬝ᵥ (NormedSpace.exp (r • A) *ᵥ ((B * Bᵀ) *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ((NormedSpace.exp (r • A))ᵀ *ᵥ v) ⬝ᵥ ((B * Bᵀ) *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (NormedSpace.exp (r • Aᵀ) *ᵥ v) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v))) := by
          rw [← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.mulVec_mulVec]
    _ = (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma integral_exp_mul_norm_sq_le_of_isAlphaReachabilityEq [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {α : ℝ} {P : Matrix n n ℝ}
    (hα : 0 < α) (hP : IsAlphaReachabilityEq A B α P) {T : ℝ} (_hT : 0 ≤ T) (v : n → ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ∫ r in (0 : ℝ)..T, Real.exp (α * r) *
        euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2) ≤
      α * (v ⬝ᵥ (P *ᵥ v)) := by
  open scoped Matrix.Norms.L2Operator in
  let F : ℝ → ℝ := fun r ↦
    Real.exp (α * r) * (v ⬝ᵥ ((NormedSpace.exp (r • A) * P * NormedSpace.exp (r • Aᵀ)) *ᵥ v))
  have hEq : A * P + P * Aᵀ + α • P = -(α⁻¹ • (B * Bᵀ)) := eq_neg_of_add_eq_zero_left hP.2
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F
        (-(α⁻¹ * (Real.exp (α * r) *
          euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2))) r := fun r _ ↦ by
    refine (weighted_quadForm_hasDerivAt A P α v r).congr_deriv ?_
    rw [hEq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      quadForm_exp_B_mul_transpose]
    ring
  have hcont : Continuous (fun r : ℝ ↦
      Real.exp (α * r) * euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    refine (continuous_euclideanNorm.comp ?_).pow 2
    exact continuous_const.matrix_mulVec (continuous_exp_smul_mulVec Aᵀ v)
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ -(α⁻¹ * (Real.exp (α * r) *
        euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2))) volume 0 T :=
    (hcont.const_mul α⁻¹).neg.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = v ⬝ᵥ (P *ᵥ v) := by simp [F]
  have hFT : 0 ≤ F T := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hq : v ⬝ᵥ ((NormedSpace.exp (T • A) * P * NormedSpace.exp (T • Aᵀ)) *ᵥ v) =
        (NormedSpace.exp (T • Aᵀ) *ᵥ v) ⬝ᵥ (P *ᵥ (NormedSpace.exp (T • Aᵀ) *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul]
    rw [hq]
    simpa [star_trivial] using hP.1.posSemidef.dotProduct_mulVec_nonneg
      (NormedSpace.exp (T • Aᵀ) *ᵥ v)
  have hbound : α⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (α * r) *
      euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) := by
    linarith [hftc, hF0, hFT]
  have hmul := mul_le_mul_of_nonneg_left hbound hα.le
  rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul

private lemma sq_integral_mul_le_mul_integral_sq {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ r, 0 ≤ f r) (hg_nn : ∀ r, 0 ≤ g r) :
    (∫ r in (0 : ℝ)..T, f r * g r) ^ 2 ≤
      (∫ r in (0 : ℝ)..T, (f r) ^ 2) * (∫ r in (0 : ℝ)..T, (g r) ^ 2) := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).2 ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((hf_cont.pow 2).intervalIntegrable 0 T)
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((hg_cont.pow 2).intervalIntegrable 0 T)
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall hg_nn) hf_mem hg_mem
  have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..T, (f r) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun r _ ↦ sq_nonneg (f r)
  have hnn2 : 0 ≤ ∫ r in (0 : ℝ)..T, (g r) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun r _ ↦ sq_nonneg (g r)
  have hnn0 : 0 ≤ ∫ r in (0 : ℝ)..T, f r * g r :=
    intervalIntegral.integral_nonneg hT fun r _ ↦ mul_nonneg (hf_nn r) (hg_nn r)
  rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_of_le hT] at hhol
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hhol
  have hsq := pow_le_pow_left₀ hnn0 hhol 2
  rwa [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq

private lemma integral_exp_neg_mul_le {α T : ℝ} (hα : 0 < α) :
    ∫ r in (0 : ℝ)..T, Real.exp (-(α * r)) ≤ α⁻¹ := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -(α⁻¹ * Real.exp (-(α * s)))) (Real.exp (-(α * r))) r :=
    fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(α * s)))
          (Real.exp (-(α * r)) * (-α)) r := by
        have hmul : HasDerivAt (fun s : ℝ ↦ (-α) * s) (-α) r := by
          simpa using (hasDerivAt_id r).const_mul (-α)
        have hfun : (fun s : ℝ ↦ Real.exp (-(α * s))) = fun s : ℝ ↦ Real.exp ((-α) * s) := by
          funext s; ring_nf
        rw [hfun]
        simpa [mul_comm] using hmul.exp
      refine (h1.const_mul α⁻¹).neg.congr_deriv ?_
      field_simp [hα.ne']
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-(α * r))) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 < Real.exp (-(α * T)) := Real.exp_pos _
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  nlinarith

private lemma sq_integral_norm_exp_le_quadForm [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {α : ℝ} {P : Matrix n n ℝ}
    (hα : 0 < α) (hP : IsAlphaReachabilityEq A B α P) {T : ℝ} (hT : 0 ≤ T) (v : n → ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ∫ r in (0 : ℝ)..T, euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v))) ^ 2 ≤
      v ⬝ᵥ (P *ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → ℝ := fun r ↦
    Real.exp ((α / 2) * r) * euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v))
  let g : ℝ → ℝ := fun r ↦ Real.exp (-((α / 2) * r))
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_euclideanNorm.comp
        (continuous_const.matrix_mulVec (continuous_exp_smul_mulVec Aᵀ v)))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hfg : ∀ r : ℝ, f r * g r = euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) := by
    intro r
    dsimp only [f, g]
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hf2 : ∀ r : ℝ, (f r) ^ 2 =
      Real.exp (α * r) * euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2 := by
    intro r
    dsimp only [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hg2 : ∀ r : ℝ, (g r) ^ 2 = Real.exp (-(α * r)) := by
    intro r
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcs := sq_integral_mul_le_mul_integral_sq hT hf_cont hg_cont
    (fun r ↦ mul_nonneg (Real.exp_pos _).le (euclideanNorm_nonneg _))
    (fun r ↦ (Real.exp_pos _).le)
  simp_rw [hfg, hf2, hg2] at hcs
  have h1 := integral_exp_mul_norm_sq_le_of_isAlphaReachabilityEq hα hP hT v
  have h2 := integral_exp_neg_mul_le (T := T) hα
  have h1_nn : 0 ≤ ∫ r in (0 : ℝ)..T, Real.exp (α * r) *
      euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun r _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ r in (0 : ℝ)..T, Real.exp (-(α * r)) :=
    intervalIntegral.integral_nonneg hT fun r _ ↦ (Real.exp_pos _).le
  have hmul : (∫ r in (0 : ℝ)..T, Real.exp (α * r) *
      euclideanNorm (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ^ 2) *
      (∫ r in (0 : ℝ)..T, Real.exp (-(α * r))) ≤ (α * (v ⬝ᵥ (P *ᵥ v))) * α⁻¹ :=
    mul_le_mul h1 h2 h2_nn (mul_nonneg hα.le
      (by simpa [star_trivial] using hP.1.posSemidef.dotProduct_mulVec_nonneg v))
  have hcancel : (α * (v ⬝ᵥ (P *ᵥ v))) * α⁻¹ = v ⬝ᵥ (P *ᵥ v) := by
    field_simp [hα.ne']
  exact hcs.trans (hmul.trans_eq hcancel)

private lemma mem_outerEllipsoid_of_support_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {x : n → ℝ} (hsupp : ∀ v : n → ℝ, v ⬝ᵥ x ≤ Real.sqrt (v ⬝ᵥ (P *ᵥ v))) :
    x ∈ outerEllipsoid P := by
  rw [mem_outerEllipsoid_iff]
  let _ : Invertible P := hP.isUnit.invertible
  let v : n → ℝ := P⁻¹ *ᵥ x
  have h1 := hsupp v
  have hv_dot : v ⬝ᵥ x = x ⬝ᵥ (P⁻¹ *ᵥ x) := by rw [dotProduct_comm]
  have hPv : v ⬝ᵥ (P *ᵥ v) = x ⬝ᵥ (P⁻¹ *ᵥ x) := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]
  rw [hv_dot, hPv] at h1
  have hnn : 0 ≤ x ⬝ᵥ (P⁻¹ *ᵥ x) := by
    simpa [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg x
  by_contra hgt
  push Not at hgt
  have hsq : Real.sqrt (x ⬝ᵥ (P⁻¹ *ᵥ x)) < x ⬝ᵥ (P⁻¹ *ᵥ x) := by
    have hlt : x ⬝ᵥ (P⁻¹ *ᵥ x) < (x ⬝ᵥ (P⁻¹ *ᵥ x)) ^ 2 := by nlinarith
    have hsqrt := Real.sqrt_lt_sqrt hnn hlt
    rwa [Real.sqrt_sq hnn] at hsqrt
  linarith

private lemma intervalIntegrable_of_isUnitLpSignal [Fintype m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IsUnitLpSignal p u T) :
    IntervalIntegrable u volume 0 T := by
  have hmemLp : MemLp (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) :=
    hu.2.trans_lt ENNReal.one_lt_top
  have hmem1 : MemLp (toEuclideanSignal u) 1 (volume.restrict (Icc 0 T)) :=
    hmemLp.mono_exponent hp
  have hint_eucl : Integrable (toEuclideanSignal u) (volume.restrict (Icc 0 T)) :=
    (memLp_one_iff_integrable).mp hmem1
  have hint_pi : Integrable u (volume.restrict (Icc 0 T)) := by
    let e : EuclideanSpace ℝ m →L[ℝ] (m → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).toContinuousLinearMap
    exact e.integrable_comp hint_eucl
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_pi

private lemma intervalIntegrable_forced_integrand [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IsUnitLpSignal p u T) :
    IntervalIntegrable
      (fun s : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) volume 0 T := by
  have hu_int : IntervalIntegrable u volume 0 T := intervalIntegrable_of_isUnitLpSignal hp hT hu
  have hBu : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 T := by
    let LB : (m → ℝ) →L[ℝ] (n → ℝ) := B.mulVecLin.toContinuousLinearMap
    exact ⟨LB.integrable_comp hu_int.1, LB.integrable_comp hu_int.2⟩
  open scoped Matrix.Norms.L2Operator in
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) =
      ∑ i : n, ∑ j : n,
        fun s ↦ (NormedSpace.exp ((T - s) • A) i j) • Pi.single i ((B *ᵥ u s) j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  open scoped Matrix.Norms.L2Operator in
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ (NormedSpace.exp ((T - s) • A)) i j) (Set.uIcc 0 T) := by
    have hc : Continuous fun s : ℝ ↦ (NormedSpace.exp ((T - s) • A)) i j :=
      ((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id))))
    exact hc.continuousOn
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i ((B *ᵥ u s) j))
      volume 0 T :=
    ⟨L.integrable_comp hBu.1, L.integrable_comp hBu.2⟩
  exact hfij.continuousOn_smul hMij

private lemma dotProduct_forcedState [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IsUnitLpSignal p u T)
    (v : n → ℝ) :
    v ⬝ᵥ forcedState A B u T =
      (open scoped Matrix.Norms.L2Operator in
        ∫ s in (0 : ℝ)..T, (Bᵀ *ᵥ (NormedSpace.exp ((T - s) • Aᵀ) *ᵥ v)) ⬝ᵥ u s) := by
  let L : (n → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul]
      cont := continuous_const.dotProduct continuous_id }
  have hint := intervalIntegrable_forced_integrand A B hp hT hu
  rw [forcedState_def]
  have hcomm := L.intervalIntegral_comp_comm hint
  change L _ = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  change v ⬝ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma integrableOn_dotProduct_forced_integrand [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IsUnitLpSignal p u T) (v : n → ℝ) :
    IntegrableOn
      (fun s ↦ open scoped Matrix.Norms.L2Operator in
        (Bᵀ *ᵥ (NormedSpace.exp ((T - s) • Aᵀ) *ᵥ v)) ⬝ᵥ u s) (Ioc 0 T) := by
  have hint := intervalIntegrable_forced_integrand A B hp hT hu
  let L : (n → ℝ) →L[ℝ] ℝ :=
    { toFun := fun y ↦ v ⬝ᵥ y
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul]
      cont := continuous_const.dotProduct continuous_id }
  have h1 := L.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint)
  refine h1.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  open scoped Matrix.Norms.L2Operator in
  change v ⬝ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma quadForm_exp_antitone_of_lyapunov_neg {A Q : Matrix n n ℝ}
    (hAQ : (-(Q * A + Aᵀ * Q)).PosDef) (x : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (open scoped Matrix.Norms.L2Operator in
      (NormedSpace.exp (t • A) *ᵥ x) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (t • A) *ᵥ x))) ≤
      x ⬝ᵥ (Q *ᵥ x) := by
  open scoped Matrix.Norms.L2Operator in
  let g : ℝ → ℝ := fun r ↦
    x ⬝ᵥ ((NormedSpace.exp (r • Aᵀ) * Q * NormedSpace.exp (r • A)) *ᵥ x)
  have hg_eq : ∀ r : ℝ, g r =
      (NormedSpace.exp (r • A) *ᵥ x) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (r • A) *ᵥ x)) := fun r ↦ by
    dsimp only [g]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
      Matrix.transpose_transpose]
  have hg_deriv : ∀ r : ℝ, HasDerivAt g
      (x ⬝ᵥ ((NormedSpace.exp (r • Aᵀ) * (Aᵀ * Q + Q * A) * NormedSpace.exp (r • A)) *ᵥ x)) r :=
    fun r ↦ by
      simpa only [Matrix.transpose_transpose] using quadForm_hasDerivAt_exp_smul Aᵀ Q x r
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ by
      rw [(hg_deriv r).deriv]
      have hq : x ⬝ᵥ ((NormedSpace.exp (r • Aᵀ) * (Aᵀ * Q + Q * A) *
          NormedSpace.exp (r • A)) *ᵥ x) =
          -((NormedSpace.exp (r • A) *ᵥ x) ⬝ᵥ
            ((-(Q * A + Aᵀ * Q)) *ᵥ (NormedSpace.exp (r • A) *ᵥ x))) := by
        rw [add_comm (Aᵀ * Q) (Q * A), Matrix.neg_mulVec, dotProduct_neg, neg_neg,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
          Matrix.transpose_transpose]
      rw [hq, neg_nonpos]
      simpa [star_trivial] using hAQ.posSemidef.dotProduct_mulVec_nonneg
        (NormedSpace.exp (r • A) *ᵥ x))
  have hle := hanti ht
  rw [hg_eq t, hg_eq 0] at hle
  simpa using hle

end Helpers

/-! ### 2. Theorems 1–4 and Lemma 1: Ellipsoidal Approximations -/

section EllipsoidalApproximations

variable {n m k : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 1**: If $\alpha > 0$ and $P \succ 0$ solve
$A P + P A^\top + \alpha P + \alpha^{-1} B B^\top = 0$, then the $L^\infty$-easily reachable set
is contained in the outer ellipsoid $\{ x \mid x^\top P^{-1} x \le 1 \}$. -/
theorem easilyReachableSet_top_subset_outerEllipsoid [Fintype m] (S : StrictProperLTI n m k)
    {α : ℝ} {P : Matrix n n ℝ} (hα : 0 < α) (hP : IsAlphaReachabilityEq S.A S.B α P) :
    easilyReachableSet S ⊤ ⊆ outerEllipsoid P := by
  rw [easilyReachableSet_def, (isClosed_outerEllipsoid P).closure_subset_iff]
  refine iUnion₂_subset fun T hT x hx ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hx
  refine mem_outerEllipsoid_of_support_bound hP.1 fun v ↦ ?_
  have hp1 : (1 : ℝ≥0∞) ≤ ⊤ := le_top
  rw [dotProduct_forcedState S.A S.B hp1 hT hu v]
  open scoped Matrix.Norms.L2Operator in
  let h : ℝ → ℝ := fun s ↦ euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v))
  have hh_cont : Continuous h :=
    continuous_euclideanNorm.comp
      (continuous_const.matrix_mulVec
        ((continuous_exp_smul_mulVec S.Aᵀ v).comp (continuous_const.sub continuous_id)))
  have hbound_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), euclideanNorm (u s) ≤ 1 := by
    have hae := ae_le_eLpNormEssSup (f := toEuclideanSignal u) (μ := volume.restrict (Icc 0 T))
    have htop : eLpNormEssSup (toEuclideanSignal u) (volume.restrict (Icc 0 T)) ≤ 1 := by
      have h2 := hu.2
      rwa [eLpNorm_exponent_top hu.1] at h2
    filter_upwards [hae] with s hs
    have hle1 : ‖toEuclideanSignal u s‖ₑ ≤ 1 := hs.trans htop
    have hof : ENNReal.ofReal (euclideanNorm (u s)) ≤ 1 := by
      rwa [← norm_toEuclideanSignal_apply u s, ofReal_norm]
    exact ENNReal.ofReal_le_one.mp hof
  have hbound_ioc : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), euclideanNorm (u s) ≤ 1 :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hbound_ae
  have hmono_int : (∫ s in (0 : ℝ)..T,
        (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ⬝ᵥ u s) ≤
      ∫ s in (0 : ℝ)..T, h s := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    have hL_int := integrableOn_dotProduct_forced_integrand S.A S.B hp1 hT hu v
    have hR_int : IntegrableOn h (Ioc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hh_cont.intervalIntegrable 0 T)
    refine integral_mono_ae hL_int hR_int ?_
    filter_upwards [hbound_ioc] with s hs
    calc (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ⬝ᵥ u s
        ≤ h s * euclideanNorm (u s) := dotProduct_le_mul_euclideanNorm _ _
      _ ≤ h s * 1 := mul_le_mul_of_nonneg_left hs (euclideanNorm_nonneg _)
      _ = h s := mul_one _
  have hsub_var : (∫ s in (0 : ℝ)..T, h s) =
      ∫ r in (0 : ℝ)..T, euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp (r • S.Aᵀ) *ᵥ v)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun r ↦ euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp (r • S.Aᵀ) *ᵥ v))) T (a := 0) (b := T)
    simpa only [h, sub_self, sub_zero] using hcomp
  have hsq := sq_integral_norm_exp_le_quadForm hα hP hT v
  have hsqrt : (∫ r in (0 : ℝ)..T,
      euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp (r • S.Aᵀ) *ᵥ v))) ≤
      Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := by
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..T,
        euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp (r • S.Aᵀ) *ᵥ v)) :=
      intervalIntegral.integral_nonneg hT fun r _ ↦ euclideanNorm_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  exact hmono_int.trans (hsub_var.le.trans hsqrt)

/-- **Theorem 2**: If $\alpha > 0$ and $Q \succ 0$ solve
$Q A + A^\top Q + \alpha Q + \alpha^{-1} C^\top C = 0$, then the inner ellipsoid
$\{ x \mid x^\top Q x \le 1 \}$ is contained in the $L^1$-hardly observable set $\mathcal{O}_1$. -/
theorem innerEllipsoid_subset_hardlyObservableSet_one [Fintype k] (S : StrictProperLTI n m k)
    {α : ℝ} {Q : Matrix n n ℝ} (hα : 0 < α) (hQ : IsAlphaObservabilityEq S.A S.C α Q) :
    innerEllipsoid Q ⊆ hardlyObservableSet S 1 := by
  intro x₀ hx₀
  rw [mem_hardlyObservableSet_iff]
  intro T hT
  rw [mem_observableSet_iff]
  have hQ' : IsAlphaReachabilityEq S.Aᵀ S.Cᵀ α Q :=
    (isAlphaObservabilityEq_iff_reachability_transpose S.A S.C α Q).mp hQ
  have hsq := sq_integral_norm_exp_le_quadForm hα hQ' hT x₀
  simp only [Matrix.transpose_transpose] at hsq
  have hle1 : (open scoped Matrix.Norms.L2Operator in
      ∫ r in (0 : ℝ)..T, euclideanNorm (S.C *ᵥ (NormedSpace.exp (r • S.A) *ᵥ x₀))) ^ 2 ≤ 1 :=
    hsq.trans (mem_innerEllipsoid_iff Q x₀ |>.mp hx₀)
  have hint_le1 : (open scoped Matrix.Norms.L2Operator in
      ∫ r in (0 : ℝ)..T, euclideanNorm (S.C *ᵥ (NormedSpace.exp (r • S.A) *ᵥ x₀))) ≤ 1 := by
    have hnn : 0 ≤ (open scoped Matrix.Norms.L2Operator in
        ∫ r in (0 : ℝ)..T, euclideanNorm (S.C *ᵥ (NormedSpace.exp (r • S.A) *ᵥ x₀))) :=
      intervalIntegral.integral_nonneg hT fun r _ ↦ euclideanNorm_nonneg _
    nlinarith
  have hcont_out : Continuous (toEuclideanSignal (freeOutput S.A S.C x₀)) :=
    (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).comp
      (continuous_const.matrix_mulVec (continuous_exp_smul_mulVec S.A x₀))
  rw [eLpNorm_one_eq_lintegral_eNorm hcont_out.aestronglyMeasurable]
  have hcont_norm : Continuous (fun r : ℝ ↦ euclideanNorm (freeOutput S.A S.C x₀ r)) :=
    continuous_euclideanNorm.comp
      (continuous_const.matrix_mulVec (continuous_exp_smul_mulVec S.A x₀))
  have hint_on : IntegrableOn (fun r : ℝ ↦ euclideanNorm (freeOutput S.A S.C x₀ r)) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hcont_norm.intervalIntegrable 0 T)
  have hlin : ∫⁻ r in Icc (0 : ℝ) T, ‖toEuclideanSignal (freeOutput S.A S.C x₀) r‖ₑ =
      ENNReal.ofReal (∫ r in Icc (0 : ℝ) T, euclideanNorm (freeOutput S.A S.C x₀ r)) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
      (Filter.Eventually.of_forall fun r ↦ euclideanNorm_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
    rw [← ofReal_norm, norm_toEuclideanSignal_apply]
  rw [hlin]
  have hIcc : ∫ r in Icc (0 : ℝ) T, euclideanNorm (freeOutput S.A S.C x₀ r) =
      ∫ r in (0 : ℝ)..T, euclideanNorm (freeOutput S.A S.C x₀ r) := by
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  rw [hIcc]
  exact ENNReal.ofReal_le_one.mpr hint_le1

/-- **Lemma 1 (i)**: If $Q \succ 0$, $Q A + A^\top Q \prec 0$, and
$Q \succeq C^\top C$, then $Q - e^{t A^\top} C^\top C e^{t A} \succeq 0$ for every $t \ge 0$. -/
theorem posSemidef_sub_exp_transpose_mul_C_mul_exp [Fintype k] {A : Matrix n n ℝ}
    {C : Matrix k n ℝ} {Q : Matrix n n ℝ} (hQ : IsLinfObservabilityIneq A C Q) {t : ℝ}
    (ht : 0 ≤ t) :
    (open scoped Matrix.Norms.L2Operator in
      Q - NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A)).PosSemidef := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
      show Qᴴ = Q from hQ.1.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    have hstep1 : x ⬝ᵥ ((NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A)) *ᵥ x) =
        (NormedSpace.exp (t • A) *ᵥ x) ⬝ᵥ ((Cᵀ * C) *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
        Matrix.transpose_transpose]
    have hstep2 : (NormedSpace.exp (t • A) *ᵥ x) ⬝ᵥ ((Cᵀ * C) *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) ≤
        (NormedSpace.exp (t • A) *ᵥ x) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) := by
      have hnn := hQ.2.2.dotProduct_mulVec_nonneg (NormedSpace.exp (t • A) *ᵥ x)
      rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    exact hstep1.le.trans (hstep2.trans (quadForm_exp_antitone_of_lyapunov_neg hQ.2.1 x ht))

/-- **Lemma 1 (ii)**: If $P \succ 0$, $A P + P A^\top \prec 0$, and
$P \succeq B B^\top$, then $P - e^{t A} B B^\top e^{t A^\top} \succeq 0$ for every $t \ge 0$. -/
theorem posSemidef_sub_exp_mul_B_mul_exp_transpose [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {P : Matrix n n ℝ} (hP : IsL1ReachabilityIneq A B P) {t : ℝ}
    (ht : 0 ≤ t) :
    (open scoped Matrix.Norms.L2Operator in
      P - NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)).PosSemidef := by
  have hQ : IsLinfObservabilityIneq Aᵀ Bᵀ P := by
    rw [isLinfObservabilityIneq_iff_l1Reachability_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    exact hP
  simpa only [Matrix.transpose_transpose] using
    posSemidef_sub_exp_transpose_mul_C_mul_exp hQ ht

/-- **Theorem 3**: If $Q \succ 0$, $Q A + A^\top Q \prec 0$, and
$Q \succeq C^\top C$, then the inner ellipsoid $\{ x \mid x^\top Q x \le 1 \}$ is contained in the
$L^\infty$-hardly observable set $\mathcal{O}_\infty$. -/
theorem innerEllipsoid_subset_hardlyObservableSet_top [Fintype k] (S : StrictProperLTI n m k)
    {Q : Matrix n n ℝ} (hQ : IsLinfObservabilityIneq S.A S.C Q) :
    innerEllipsoid Q ⊆ hardlyObservableSet S ⊤ := by
  intro x₀ hx₀
  rw [mem_hardlyObservableSet_iff]
  intro T _
  rw [mem_observableSet_iff]
  have hcont : Continuous (toEuclideanSignal (freeOutput S.A S.C x₀)) :=
    (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).comp
      (continuous_const.matrix_mulVec (continuous_exp_smul_mulVec S.A x₀))
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  refine essSup_le_of_ae_le 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← ofReal_norm, norm_toEuclideanSignal_apply]
  refine ENNReal.ofReal_le_one.mpr ?_
  have hpsd := posSemidef_sub_exp_transpose_mul_C_mul_exp hQ ht.1
  have hnn := hpsd.dotProduct_mulVec_nonneg x₀
  open scoped Matrix.Norms.L2Operator in
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  have hnorm_sq : euclideanNorm (freeOutput S.A S.C x₀ t) ^ 2 =
      (open scoped Matrix.Norms.L2Operator in
        x₀ ⬝ᵥ ((NormedSpace.exp (t • S.Aᵀ) * (S.Cᵀ * S.C) *
          NormedSpace.exp (t • S.A)) *ᵥ x₀)) := by
    open scoped Matrix.Norms.L2Operator in
    rw [euclideanNorm_sq, freeOutput_def]
    calc (S.C *ᵥ (NormedSpace.exp (t • S.A) *ᵥ x₀)) ⬝ᵥ
            (S.C *ᵥ (NormedSpace.exp (t • S.A) *ᵥ x₀))
        = (NormedSpace.exp (t • S.A) *ᵥ x₀) ⬝ᵥ
            ((S.Cᵀ * S.C) *ᵥ (NormedSpace.exp (t • S.A) *ᵥ x₀)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              dotProduct_comm]
      _ = x₀ ⬝ᵥ ((NormedSpace.exp (t • S.Aᵀ) * (S.Cᵀ * S.C) *
            NormedSpace.exp (t • S.A)) *ᵥ x₀) := by
            symm
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
              Matrix.transpose_transpose]
  have hle1 : euclideanNorm (freeOutput S.A S.C x₀ t) ^ 2 ≤ 1 := by
    rw [hnorm_sq]
    exact hnn.trans (mem_innerEllipsoid_iff Q x₀ |>.mp hx₀)
  nlinarith [euclideanNorm_nonneg (freeOutput S.A S.C x₀ t)]

/-- **Theorem 4**: If $P \succ 0$, $A P + P A^\top \prec 0$, and
$P \succeq B B^\top$, then the $L^1$-easily reachable set is contained in the outer ellipsoid
$\{ x \mid x^\top P^{-1} x \le 1 \}$. -/
theorem easilyReachableSet_one_subset_outerEllipsoid [Fintype m] (S : StrictProperLTI n m k)
    {P : Matrix n n ℝ} (hP : IsL1ReachabilityIneq S.A S.B P) :
    easilyReachableSet S 1 ⊆ outerEllipsoid P := by
  rw [easilyReachableSet_def, (isClosed_outerEllipsoid P).closure_subset_iff]
  refine iUnion₂_subset fun T hT x hx ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hx
  refine mem_outerEllipsoid_of_support_bound hP.1 fun v ↦ ?_
  rw [dotProduct_forcedState S.A S.B le_rfl hT hu v]
  have hnorm_u_int : IntegrableOn (fun s ↦ euclideanNorm (u s)) (Icc 0 T) := by
    have hmem : MemLp (toEuclideanSignal u) 1 (volume.restrict (Icc 0 T)) :=
      hu.2.trans_lt ENNReal.one_lt_top
    have hint := (memLp_one_iff_integrable).mp hmem
    have hnorm : Integrable (fun s ↦ euclideanNorm (u s)) (volume.restrict (Icc 0 T)) := by
      simpa only [norm_toEuclideanSignal_apply] using hint.norm
    exact hnorm
  have hnorm_u_le1 : ∫ s in (0 : ℝ)..T, euclideanNorm (u s) ≤ 1 := by
    have h2 := hu.2
    rw [eLpNorm_one_eq_lintegral_eNorm hu.1] at h2
    have hlin : ∫⁻ s in Icc (0 : ℝ) T, ‖toEuclideanSignal u s‖ₑ =
        ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, euclideanNorm (u s)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hnorm_u_int
        (Filter.Eventually.of_forall fun s ↦ euclideanNorm_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [← ofReal_norm, norm_toEuclideanSignal_apply]
    rw [hlin] at h2
    have hIcc : ∫ s in Icc (0 : ℝ) T, euclideanNorm (u s) =
        ∫ s in (0 : ℝ)..T, euclideanNorm (u s) := by
      rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
    rw [hIcc] at h2
    exact (ENNReal.ofReal_le_one).mp h2
  have hpt : ∀ s ∈ Ioc (0 : ℝ) T,
      (open scoped Matrix.Norms.L2Operator in
        (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ⬝ᵥ u s) ≤
      Real.sqrt (v ⬝ᵥ (P *ᵥ v)) * euclideanNorm (u s) := fun s hs ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
    have hpsd := posSemidef_sub_exp_mul_B_mul_exp_transpose hP hTs
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
      quadForm_exp_B_mul_transpose] at hnn
    have hle_sqrt : euclideanNorm (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ≤
        Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := by
      rw [← Real.sqrt_sq (euclideanNorm_nonneg _)]
      exact Real.sqrt_le_sqrt hnn
    exact (dotProduct_le_mul_euclideanNorm _ _).trans
      (mul_le_mul_of_nonneg_right hle_sqrt (euclideanNorm_nonneg _))
  have hL_int := integrableOn_dotProduct_forced_integrand S.A S.B le_rfl hT hu v
  have hR_int : IntegrableOn (fun s ↦ Real.sqrt (v ⬝ᵥ (P *ᵥ v)) * euclideanNorm (u s)) (Ioc 0 T) :=
    (hnorm_u_int.mono_set Ioc_subset_Icc_self).const_mul _
  calc (open scoped Matrix.Norms.L2Operator in
        ∫ s in (0 : ℝ)..T, (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ⬝ᵥ u s)
      = (open scoped Matrix.Norms.L2Operator in
          ∫ s in Ioc (0 : ℝ) T, (S.Bᵀ *ᵥ (NormedSpace.exp ((T - s) • S.Aᵀ) *ᵥ v)) ⬝ᵥ u s) :=
        intervalIntegral.integral_of_le hT
    _ ≤ ∫ s in Ioc (0 : ℝ) T, Real.sqrt (v ⬝ᵥ (P *ᵥ v)) * euclideanNorm (u s) :=
        setIntegral_mono_on hL_int hR_int measurableSet_Ioc hpt
    _ = Real.sqrt (v ⬝ᵥ (P *ᵥ v)) * ∫ s in (0 : ℝ)..T, euclideanNorm (u s) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hT]
    _ ≤ Real.sqrt (v ⬝ᵥ (P *ᵥ v)) * 1 :=
        mul_le_mul_of_nonneg_left hnorm_u_le1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := mul_one _

end EllipsoidalApproximations

end Papers.arxiv_2302_09413
