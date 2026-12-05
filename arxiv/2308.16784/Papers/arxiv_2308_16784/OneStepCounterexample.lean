module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuigen Liu, Sebastian Reich, Xin T. Tong,
   "Dropout Ensemble Kalman Inversion for High Dimensional Inverse Problems", arXiv:2308.16784,
   https://arxiv.org/abs/2308.16784, DOI: https://doi.org/10.1137/23m159860x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16784.OneStep

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2308_16784.LinearizationError
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexample to the One-Step DEKI Inequality Without `M`-Lipschitz `H`

Formalization of a concrete regularized inverse-problem counterexample (`d_u = 1, d_y = 2, J = 2`)
showing that Lemma 3.2 in Shuigen Liu, Sebastian Reich, and Xin T. Tong,
*Dropout ensemble Kalman inversion for high dimensional inverse problems* (`arXiv:2308.16784`,
SIAM J. Numer. Anal., 2025) fails under Assumptions 3.1 alone when `H` is
not assumed `M`-Lipschitz.

## Main declarations

- `Papers.arxiv_2308_16784.not_lem_onestep_without_lipschitz`.

## Source correspondence

From `DEKI.tex` (`arXiv:2308.16784`):
- Section 3.1 (`\label{asm:main}`, lines 262–289), Section 3.3 (`\label{lem:onestep}`,
  lines 493–508), and Appendix A.2 (`\label{eq:pfdecaytermbound}`, lines 898–908).
-/

public section

namespace Papers.arxiv_2308_16784

open Filter MeasureTheory Finset ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace unitInterval

section Counterexample

private noncomputable def ceForward (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (20 * u.ofLp 0), Real.sin (20 * u.ofLp 0)]

private noncomputable def ceRegForward :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 1)) :=
  regForward ceForward (1 : Matrix (Fin 1) (Fin 1) ℝ)

private noncomputable def ceData : EuclideanSpace ℝ (Fin (2 + 1)) :=
  regData (d_u := 1) (0 : EuclideanSpace ℝ (Fin 2))

private def ceHlin : ℕ → Matrix (Fin (2 + 1)) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of ![![(1 : ℝ)], ![0], ![1]]

private lemma ceRegForward_ofLp (u : EuclideanSpace ℝ (Fin 1)) :
    (ceRegForward u).ofLp = ![Real.cos (20 * u.ofLp 0), Real.sin (20 * u.ofLp 0), u.ofLp 0] := by
  ext s
  fin_cases s <;>
    simp [ceRegForward, ceForward, Fin.append, Fin.addCases, Matrix.one_mulVec]

private lemma ceData_eq_zero : ceData = 0 := by
  ext s
  fin_cases s <;> simp [ceData, Fin.append, Fin.addCases]

private lemma ce_loss_eq (u : EuclideanSpace ℝ (Fin 1)) :
    loss ceRegForward ceData u = (1 / 2 : ℝ) + (1 / 2 : ℝ) * (u.ofLp 0) ^ 2 := by
  rw [loss_def, ceData_eq_zero, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
  change (1 / 2 : ℝ) * ∑ s : Fin 3, ‖(ceRegForward u).ofLp s‖ ^ 2 = _
  rw [ceRegForward_ofLp, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  have htrig : Real.cos (20 * u.ofLp 0) ^ 2 + Real.sin (20 * u.ofLp 0) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (20 * u.ofLp 0)
  linarith

private lemma ce_proj0_contDiff :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private lemma ce_coord0_hasFDerivAt (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 0)
      ((-20 * Real.sin (20 * u.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 0) =
      fun w ↦ Real.cos (20 * e0 w) := by
    ext w; rw [ceRegForward_ofLp]; rfl
  rw [hfn]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 20 * e0 w) ((20 : ℝ) • e0) u := by
    simpa using e0.hasFDerivAt.const_mul (20 : ℝ)
  have hcomp := (Real.hasDerivAt_cos (20 * e0 u)).comp_hasFDerivAt u hlin
  have hder : (-Real.sin (20 * e0 u)) • ((20 : ℝ) • e0) =
      (-20 * Real.sin (20 * u.ofLp 0)) • e0 := by
    rw [smul_smul]; congr 1; change -Real.sin (20 * u.ofLp 0) * 20 = _; ring
  exact hder ▸ hcomp

private lemma ce_coord1_hasFDerivAt (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 1)
      ((20 * Real.cos (20 * u.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 1) =
      fun w ↦ Real.sin (20 * e0 w) := by
    ext w; rw [ceRegForward_ofLp]; rfl
  rw [hfn]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 20 * e0 w) ((20 : ℝ) • e0) u := by
    simpa using e0.hasFDerivAt.const_mul (20 : ℝ)
  have hcomp := (Real.hasDerivAt_sin (20 * e0 u)).comp_hasFDerivAt u hlin
  have hder : (Real.cos (20 * e0 u)) • ((20 : ℝ) • e0) =
      (20 * Real.cos (20 * u.ofLp 0)) • e0 := by
    rw [smul_smul]; congr 1; change Real.cos (20 * u.ofLp 0) * 20 = _; ring
  exact hder ▸ hcomp

private lemma ce_coord2_hasFDerivAt (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 2) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
    ext w; rw [ceRegForward_ofLp]; rfl
  rw [hfn]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma ce_hasBoundedHessian : HasBoundedHessian ceRegForward 400 := by
  have hcd : ContDiff ℝ 2 ceRegForward := by
    have hpi : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp) := by
      rw [contDiff_pi]
      intro s
      fin_cases s
      · change ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 0)
        have hfn : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 0) =
            fun u ↦ Real.cos (20 * u.ofLp 0) := by ext u; rw [ceRegForward_ofLp]; rfl
        rw [hfn]
        exact Real.contDiff_cos.comp (contDiff_const.mul ce_proj0_contDiff)
      · change ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 1)
        have hfn : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 1) =
            fun u ↦ Real.sin (20 * u.ofLp 0) := by ext u; rw [ceRegForward_ofLp]; rfl
        rw [hfn]
        exact Real.contDiff_sin.comp (contDiff_const.mul ce_proj0_contDiff)
      · change ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 2)
        have hfn : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward u).ofLp 2) =
            fun u ↦ u.ofLp 0 := by ext u; rw [ceRegForward_ofLp]; rfl
        rw [hfn]
        exact ce_proj0_contDiff
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi
  refine ⟨hcd, by norm_num, fun u ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have he0_norm : ‖e0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    exact PiLp.norm_apply_le v (0 : Fin 1)
  have hfd0 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) v) =
      fun v ↦ (-20 * Real.sin (20 * e0 v)) • e0 :=
    funext fun v ↦ (ce_coord0_hasFDerivAt v).fderiv
  have hfd1 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) v) =
      fun v ↦ (20 * Real.cos (20 * e0 v)) • e0 :=
    funext fun v ↦ (ce_coord1_hasFDerivAt v).fderiv
  have hfd2 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 2) v) = fun _ ↦ e0 :=
    funext fun v ↦ (ce_coord2_hasFDerivAt v).fderiv
  have hlin20 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ 20 * e0 v) ((20 : ℝ) • e0) u := by
    simpa using e0.hasFDerivAt.const_mul (20 : ℝ)
  have hd2_0 : ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) v) u‖ ≤
      400 * |Real.cos (20 * u.ofLp 0)| := by
    rw [hfd0]
    have h1 := ((Real.hasDerivAt_sin (20 * e0 u)).comp_hasFDerivAt u hlin20).const_mul (-20)
    have hder : (-20 : ℝ) • ((Real.cos (20 * e0 u)) • ((20 : ℝ) • e0)) =
        (-400 * Real.cos (20 * u.ofLp 0)) • e0 := by
      rw [smul_smul, smul_smul]; congr 1; change -20 * Real.cos (20 * u.ofLp 0) * 20 = _; ring
    have hs : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ -20 * Real.sin (20 * e0 v))
        ((-400 * Real.cos (20 * u.ofLp 0)) • e0) u := hder ▸ h1
    rw [(hs.smul_const e0).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      norm_smul, Real.norm_eq_abs]
    have hv : |e0 v| ≤ ‖v‖ := by
      have h := e0.le_opNorm v
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_of_le_one_left (norm_nonneg v) he0_norm)
    have hmul : |-400 * Real.cos (20 * u.ofLp 0) * e0 v| * ‖e0‖ ≤
        (400 * |Real.cos (20 * u.ofLp 0)| * |e0 v|) * 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400)]
      exact mul_le_mul_of_nonneg_left he0_norm (by positivity)
    calc |-400 * Real.cos (20 * u.ofLp 0) * e0 v| * ‖e0‖
        ≤ 400 * |Real.cos (20 * u.ofLp 0)| * |e0 v| * 1 := hmul
      _ ≤ 400 * |Real.cos (20 * u.ofLp 0)| * ‖v‖ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hd2_1 : ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) v) u‖ ≤
      400 * |Real.sin (20 * u.ofLp 0)| := by
    rw [hfd1]
    have h1 := ((Real.hasDerivAt_cos (20 * e0 u)).comp_hasFDerivAt u hlin20).const_mul 20
    have hder : (20 : ℝ) • ((-Real.sin (20 * e0 u)) • ((20 : ℝ) • e0)) =
        (-400 * Real.sin (20 * u.ofLp 0)) • e0 := by
      rw [smul_smul, smul_smul]; congr 1; change 20 * -Real.sin (20 * u.ofLp 0) * 20 = _; ring
    have hs : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ 20 * Real.cos (20 * e0 v))
        ((-400 * Real.sin (20 * u.ofLp 0)) • e0) u := hder ▸ h1
    rw [(hs.smul_const e0).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      norm_smul, Real.norm_eq_abs]
    have hv : |e0 v| ≤ ‖v‖ := by
      have h := e0.le_opNorm v
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_of_le_one_left (norm_nonneg v) he0_norm)
    have hmul : |-400 * Real.sin (20 * u.ofLp 0) * e0 v| * ‖e0‖ ≤
        (400 * |Real.sin (20 * u.ofLp 0)| * |e0 v|) * 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400)]
      exact mul_le_mul_of_nonneg_left he0_norm (by positivity)
    calc |-400 * Real.sin (20 * u.ofLp 0) * e0 v| * ‖e0‖
        ≤ 400 * |Real.sin (20 * u.ofLp 0)| * |e0 v| * 1 := hmul
      _ ≤ 400 * |Real.sin (20 * u.ofLp 0)| * ‖v‖ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hd2_2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 2) v) u = 0 := by
    rw [hfd2]; exact (hasFDerivAt_const _ u).fderiv
  change Real.sqrt (∑ s : Fin 3,
      ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp s) v) u‖ ^ 2) ≤ 400
  rw [Fin.sum_univ_three, hd2_2, ContinuousLinearMap.opNorm_zero, zero_pow two_ne_zero, add_zero]
  have hsq : ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) v) u‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) v) u‖ ^ 2 ≤ 400 ^ 2 := by
    have h0 := pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hd2_0 2
    have h1 := pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hd2_1 2
    rw [mul_pow, sq_abs] at h0 h1
    have htrig := Real.cos_sq_add_sin_sq (20 * u.ofLp 0)
    nlinarith
  calc Real.sqrt _ ≤ Real.sqrt (400 ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 400 := Real.sqrt_sq (by norm_num)

private lemma ce_hasBoundedLinearizations : HasBoundedLinearizations ceHlin 1 2 := by
  refine ⟨zero_lt_one, by norm_num, fun n ↦ ?_⟩
  have hmul : (ceHlin n)ᵀ * ceHlin n = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    change ∑ k : Fin 3, (ceHlin n)ᵀ 0 k * ceHlin n k 0 = 2 * 1
    rw [Fin.sum_univ_three]
    simp [ceHlin]
    norm_num
  rw [hmul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosSemidef.one).smul (by norm_num)
  · rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosSemidef.one).smul (by norm_num)

private lemma ce_gradient (u : EuclideanSpace ℝ (Fin 1)) :
    gradient (loss ceRegForward ceData) u = u := by
  have hfn : loss ceRegForward ceData =
      fun v ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    ext v
    rw [ce_loss_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hgrad : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖v‖ ^ 2) u u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ u) u := by
      have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
      have heq : (fun t : EuclideanSpace ℝ (Fin 1) ↦ ⟪id t, id t⟫_ℝ) = fun v ↦ ‖v‖ ^ 2 := by
        ext v; exact real_inner_self_eq_norm_sq v
      rw [heq] at h
      convert h using 1
      ext v
      simp [real_inner_comm, two_mul]
    have hmul := (hsq.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
    convert hmul using 1
    ext v
    simp
  rw [hfn]
  exact hgrad.gradient

private lemma ce_isLSmooth : IsLSmooth (loss ceRegForward ceData) 1 := by
  have hdiff : Differentiable ℝ (loss ceRegForward ceData) := fun u ↦ by
    have hd : Differentiable ℝ ceRegForward := ce_hasBoundedHessian.1.differentiable (by decide)
    exact (hasGradientAt_loss (hd u) (z := ceData)).differentiableAt
  refine ⟨hdiff, zero_lt_one, fun u v ↦ ?_⟩
  rw [ce_gradient u, ce_gradient v, one_mul]

private lemma ce_satisfiesPL : SatisfiesPL (loss ceRegForward ceData) (1 / 2) 2 := by
  refine ⟨by norm_num, fun u ↦ ?_, ⟨0, ?_⟩, fun u ↦ ?_⟩
  · rw [ce_loss_eq]; nlinarith [sq_nonneg (u.ofLp 0)]
  · rw [ce_loss_eq]; simp
  · rw [ce_loss_eq, ce_gradient u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith

private lemma ce_jacMatrix_apply (u : EuclideanSpace ℝ (Fin 1)) (s : Fin 3) :
    jacMatrix ceRegForward u s 0 =
      (![-20 * Real.sin (20 * u.ofLp 0), 20 * Real.cos (20 * u.ofLp 0), 1] : Fin 3 → ℝ) s := by
  have hd : DifferentiableAt ℝ ceRegForward u :=
    (ce_hasBoundedHessian.1.differentiable (by decide)) u
  rw [jacMatrix_apply]
  have hcoord : (fderiv ℝ ceRegForward u (EuclideanSpace.single (0 : Fin 1) 1)).ofLp s =
      fderiv ℝ (fun w ↦ (ceRegForward w).ofLp s) u (EuclideanSpace.single (0 : Fin 1) 1) := by
    have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
    exact (congrArg (fun L ↦ L (EuclideanSpace.single (0 : Fin 1) 1)) hcomp).symm
  rw [hcoord]
  fin_cases s
  · change fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) u (EuclideanSpace.single (0 : Fin 1) 1) = _
    rw [(ce_coord0_hasFDerivAt u).fderiv]
    simp [EuclideanSpace.single]
  · change fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) u (EuclideanSpace.single (0 : Fin 1) 1) = _
    rw [(ce_coord1_hasFDerivAt u).fderiv]
    simp [EuclideanSpace.single]
  · change fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 2) u (EuclideanSpace.single (0 : Fin 1) 1) = _
    rw [(ce_coord2_hasFDerivAt u).fderiv]
    simp [EuclideanSpace.single]

private lemma l2_opNorm_one_fin1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have he : ‖e‖ = 1 := by simp [e]
  have h := (1 : Matrix (Fin 1) (Fin 1) ℝ).l2_opNorm_mulVec e
  rw [Matrix.one_mulVec] at h
  have h1 : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm e.ofLp‖ = 1 := by simp [he]
  rw [h1, he, mul_one] at h
  exact h

private lemma integral_bernoulliMaskMeasure_one (p : unitInterval) (f : (Fin 1 → ℝ) → ℝ) :
    ∫ ρ, f ρ ∂(bernoulliMaskMeasure 1 p) =
      (p : ℝ) * f (fun _ ↦ 1) + (1 - (p : ℝ)) * f (fun _ ↦ 0) := by
  let g : ℝ → ℝ := fun x ↦ if x = 1 then f (fun _ ↦ 1) else f (fun _ ↦ 0)
  have hae : ∀ᵐ ρ ∂(bernoulliMaskMeasure 1 p), f ρ = g (ρ 0) := by
    filter_upwards [ae_mem_zero_one_bernoulliMaskMeasure 1 p] with ρ hρ
    have hρeq : ρ = fun _ ↦ ρ 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rcases hρ 0 with h0 | h1
    · rw [hρeq, h0]; simp [g]
    · rw [hρeq, h1]; simp [g]
  have hg_meas : Measurable g :=
    measurable_const.ite (measurableSet_singleton (1 : ℝ)) measurable_const
  rw [integral_congr_ae hae]
  have hcomp : ∫ ρ, g (ρ 0) ∂(bernoulliMaskMeasure 1 p) =
      ∫ x : ℝ, g x ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
    simpa [bernoulliMaskMeasure_def] using MeasureTheory.integral_comp_eval
      (μ := fun _ : Fin 1 ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p)
      (f := g) hg_meas.aestronglyMeasurable (i := (0 : Fin 1))
  rw [hcomp, ProbabilityTheory.integral_bernoulliMeasure]
  simp [g]

/-- Counterexample showing that the one-step DEKI inequality fails without the `M`-Lipschitz
hypothesis `∀ u, ‖fderiv ℝ H u‖ ≤ M` on `H`: for the regularized problem
`G(u) = (cos(20 u), sin(20 u))`, `C0InvSqrt = 1`, `y = 0` (`d_u = 1, d_y = 2, J = 2`), every
hypothesis of `HasBoundedHessian`, `HasBoundedLinearizations`, `IsLSmooth`, `SatisfiesPL`, step
size bounds, zero-sum initial deviations, and positive projector diagonal holds, yet the expected
one-step excess loss strictly exceeds `(1 - 2 * β₀ + Δ₀) * (loss H z uBar₀ - lMin) + Δ₀ * lMin`. -/
theorem not_lem_onestep_without_lipschitz :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (C0InvSqrt : Matrix (Fin 1) (Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (Hlin : ℕ → Matrix (Fin (2 + 1)) (Fin 1) ℝ)
      (Hbound γ M θ μ L lMin c : ℝ) (p : unitInterval)
      (uBar₀ : EuclideanSpace ℝ (Fin 1)) (τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let H := regForward G C0InvSqrt
      let z := regData (d_u := 1) y
      let C₀ := empCov τ₀ τ₀
      HasBoundedHessian H Hbound ∧
      HasBoundedLinearizations Hlin γ M ∧
      IsLSmooth (loss H z) L ∧
      SatisfiesPL (loss H z) lMin c ∧
      (0 < θ ∧ θ ≤ M⁻¹ ^ 2) ∧
      (0 < μ ∧ μ ≤ L⁻¹) ∧
      (0 < (p : ℝ) ∧ (p : ℝ) < 1) ∧
      ∑ j : Fin 2, τ₀ j = 0 ∧
      ∃ hr : 0 < C₀.rank,
        0 < Finset.univ.inf' Finset.univ_nonempty
          (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) ∧
        ¬ (∫ ρ, (loss H z (dekiMeanStep H z (μ * ‖C₀‖⁻¹) uBar₀ τ₀ ρ) - lMin)
              ∂(bernoulliMaskMeasure 1 p) ≤
            (1 - 2 * beta0 C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c μ p +
                deltaN 2 Hbound M L μ ‖C₀‖) * (loss H z uBar₀ - lMin) +
              deltaN 2 Hbound M L μ ‖C₀‖ * lMin) := by
  let ε : ℝ := (10 : ℝ) ^ (-(7 : ℤ))
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ε]
  let τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![v₀, -v₀]
  let uBar₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hε_pos : 0 < ε := by positivity
  have hτ₀_sum : ∑ j : Fin 2, τ₀ j = 0 := by
    ext i; fin_cases i; simp [τ₀, v₀, Fin.sum_univ_two]
  have hC₀_eq : empCov τ₀ τ₀ = (2 * ε ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [empCov_apply, Fin.sum_univ_two, τ₀, v₀]
    ring
  have hC₀_norm : ‖empCov τ₀ τ₀‖ = 2 * ε ^ 2 := by
    rw [hC₀_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε ^ 2),
      l2_opNorm_one_fin1, mul_one]
  have hC₀_diag : ∀ s : Fin 1, 0 < empCov τ₀ τ₀ s s := fun s ↦ by
    fin_cases s
    rw [hC₀_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    positivity
  have hP_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s) :=
    (pos_min_diag_projMatrix_iff (posSemidef_empCov_self (by decide) τ₀)).mpr hC₀_diag
  have hr : 0 < (empCov τ₀ τ₀).rank := by
    have htr : ∑ s : Fin 1,
        projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s =
        ((empCov τ₀ τ₀).rank : ℝ) := by
      simpa [Matrix.trace] using trace_projMatrix (posSemidef_empCov_self (by decide) τ₀)
    have hpos : (0 : ℝ) < ∑ s : Fin 1,
        projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s :=
      Finset.sum_pos (fun s _ ↦ lt_of_lt_of_le hP_pos (Finset.inf'_le _ (Finset.mem_univ s)))
        Finset.univ_nonempty
    rw [htr] at hpos
    exact_mod_cast hpos
  have hr_eq : (empCov τ₀ τ₀).rank = 1 :=
    le_antisymm (by simpa using (empCov τ₀ τ₀).rank_le_card_width) hr
  have hP_eq : Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s) = 1 := by
    have htr := trace_projMatrix (posSemidef_empCov_self (by decide) τ₀)
    rw [hr_eq, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply] at htr
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simpa [huniv] using htr
  have hκ_eq : condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self (by decide) τ₀) hr 1 2 =
      6 := by
    rw [condUpperBound_def, modCondNum_def]
    have h0eq : (⟨0, lt_of_lt_of_le hr (empCov τ₀ τ₀).rank_le_card_width⟩ :
        Fin (Fintype.card (Fin 1))) =
        ⟨(empCov τ₀ τ₀).rank - 1,
          (Nat.sub_lt hr zero_lt_one).trans_le (empCov τ₀ τ₀).rank_le_card_width⟩ := by
      ext; simp [hr_eq]
    have h0pos : 0 < (posSemidef_empCov_self (by decide : 2 ≤ 2) τ₀).isHermitian.eigenvalues₀
        ⟨0, lt_of_lt_of_le hr (empCov τ₀ τ₀).rank_le_card_width⟩ := by
      rw [h0eq]
      exact eigenvalues₀_rank_sub_one_pos (posSemidef_empCov_self (by decide) τ₀) hr
    rw [← h0eq, div_self h0pos.ne']
    norm_num
  have hβ₀_eq : beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self (by decide) τ₀) hr 1 2 2 1 p =
      3 / 400 := by
    rw [beta0_def, hκ_eq, hP_eq]
    norm_num [p]
  have hΔ₀_lt : deltaN 2 400 2 1 1 ‖empCov τ₀ τ₀‖ < 5 / 10000 := by
    rw [deltaN_def, hC₀_norm]
    have hsqrt_le : Real.sqrt (2 * ε ^ 2) ≤ 2 * ε := by
      calc Real.sqrt (2 * ε ^ 2) ≤ Real.sqrt ((2 * ε) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
        _ = 2 * ε := Real.sqrt_sq (by positivity)
    have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.one_rpow, Real.sqrt_one]
    have hε_val : ε = 1 / 10000000 := by dsimp [ε]; norm_num
    rw [hε_val] at hsqrt_le ⊢
    linarith
  let hTilde : ℝ := 1 * ‖empCov τ₀ τ₀‖⁻¹
  have hhTilde_pos : 0 < hTilde := by dsimp [hTilde]; rw [hC₀_norm]; positivity
  have hu0_loss : loss ceRegForward ceData uBar₀ = 1 := by
    rw [ce_loss_eq]; simp [uBar₀]; norm_num
  have hstep0 : dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 0) = uBar₀ := by
    rw [dekiMeanStep_eq_devMatrix_form (by decide : 2 ≤ 2)]
    have hT0 : devMatrix (fun j ↦ dropVec (fun _ ↦ (0 : ℝ)) (τ₀ j)) = 0 := by
      ext s j; simp [devMatrix_apply, dropVec_apply]
    simp [hT0]
  have hGN1 : (gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)).ofLp 0 =
      401 / 402 := by
    have hdrop1 : dropCovUU τ₀ (fun _ ↦ 1) = empCov τ₀ τ₀ := by
      ext s t; simp [dropCovUU_def, empCov_apply, dropVec_def]
    have hC1 : hTilde • dropCovUU τ₀ (fun _ ↦ 1) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hdrop1, hC₀_eq, smul_smul]
      have hmul : hTilde * (2 * ε ^ 2) = 1 := by
        dsimp [hTilde]; rw [hC₀_norm, one_mul, inv_mul_cancel₀ (by positivity)]
      rw [hmul, one_smul]
    let G := jacMatrix ceRegForward uBar₀
    have hGtG : Gᵀ * G = (401 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      change ∑ k : Fin 3, Gᵀ 0 k * G k 0 = (401 : ℝ) * 1
      rw [Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, G, ce_jacMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have htrig := Real.cos_sq_add_sin_sq (20 * uBar₀.ofLp 0)
      nlinarith
    have hinv_comm : Gᵀ * (1 + G * Gᵀ)⁻¹ = (1 + Gᵀ * G)⁻¹ * Gᵀ := by
      have h1 : IsUnit (1 + G * Gᵀ) := by
        have hpsd : (G * Gᵀ).PosSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self Gᵀ
        exact (Matrix.PosDef.one.add_posSemidef hpsd).isUnit
      have h2 : IsUnit (1 + Gᵀ * G) := by
        have hpsd : (Gᵀ * G).PosSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self G
        exact (Matrix.PosDef.one.add_posSemidef hpsd).isUnit
      let _ : Invertible (1 + G * Gᵀ) := h1.invertible
      let _ : Invertible (1 + Gᵀ * G) := h2.invertible
      have heq : (1 + Gᵀ * G) * Gᵀ = Gᵀ * (1 + G * Gᵀ) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      calc Gᵀ * (1 + G * Gᵀ)⁻¹
          = (1 + Gᵀ * G)⁻¹ * ((1 + Gᵀ * G) * Gᵀ) * (1 + G * Gᵀ)⁻¹ := by
              rw [← Matrix.mul_assoc ((1 + Gᵀ * G)⁻¹), Matrix.inv_mul_of_invertible,
                Matrix.one_mul]
        _ = (1 + Gᵀ * G)⁻¹ * (Gᵀ * (1 + G * Gᵀ)) * (1 + G * Gᵀ)⁻¹ := by rw [heq]
        _ = (1 + Gᵀ * G)⁻¹ * Gᵀ * ((1 + G * Gᵀ) * (1 + G * Gᵀ)⁻¹) := by simp [Matrix.mul_assoc]
        _ = (1 + Gᵀ * G)⁻¹ * Gᵀ := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    have hinv_val : (1 + Gᵀ * G)⁻¹ = ((402 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hGtG, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, ← add_smul]
      norm_num
    have hGres : (Gᵀ *ᵥ (ceData - ceRegForward uBar₀).ofLp) 0 = -1 := by
      rw [ceData_eq_zero, zero_sub]
      change ∑ k : Fin 3, Gᵀ 0 k * (-(ceRegForward uBar₀).ofLp k) = -1
      rw [Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, G, ce_jacMatrix_apply, ceRegForward_ofLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      simp only [uBar₀, Matrix.cons_val_zero]
      ring
    have hstep_eq : (gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)).ofLp 0 =
        uBar₀.ofLp 0 + (((1 + Gᵀ * G)⁻¹ * Gᵀ) *ᵥ (ceData - ceRegForward uBar₀).ofLp) 0 := by
      change uBar₀.ofLp 0 +
        ((hTilde • dropCovUU τ₀ (fun _ ↦ 1) * Gᵀ *
          (1 + hTilde • (G * dropCovUU τ₀ (fun _ ↦ 1) * Gᵀ))⁻¹) *ᵥ
            (ceData - ceRegForward uBar₀).ofLp) 0 = _
      have hGmid : hTilde • (G * dropCovUU τ₀ (fun _ ↦ 1) * Gᵀ) = G * Gᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hC1, Matrix.mul_one]
      rw [hC1, Matrix.one_mul, hGmid, hinv_comm]
    rw [hstep_eq, ← Matrix.mulVec_mulVec, hinv_val, Matrix.smul_mulVec, Pi.smul_apply,
      Matrix.one_mulVec, smul_eq_mul, hGres]
    simp only [uBar₀, Matrix.cons_val_zero]
    norm_num
  have hdiff1 : ‖dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1) -
      gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)‖ ≤ 1 / 10000 := by
    have hlin := norm_dekiMeanStep_sub_gaussNewtonStep_le_sqrt (by decide : 2 ≤ 2) ceData
      hhTilde_pos.le ce_hasBoundedHessian uBar₀ hτ₀_sum (fun _ ↦ 1)
    have hdrop1 : dropCovUU τ₀ (fun _ ↦ 1) = empCov τ₀ τ₀ := by
      ext s t; simp [dropCovUU_def, empCov_apply, dropVec_def]
    rw [hdrop1, hC₀_norm] at hlin
    have hres_norm : ‖ceData - ceRegForward uBar₀‖ = Real.sqrt 2 := by
      have hsq : ‖ceData - ceRegForward uBar₀‖ ^ 2 = 2 := by
        have h := ce_loss_eq uBar₀
        rw [loss_def] at h
        simp only [uBar₀, Matrix.cons_val_zero] at h
        linarith
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcancel : hTilde * (2 * ε ^ 2 * Real.sqrt (2 * ε ^ 2)) = Real.sqrt (2 * ε ^ 2) := by
      dsimp [hTilde]
      rw [hC₀_norm, one_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hprod : Real.sqrt (2 * ε ^ 2) * Real.sqrt 2 = 2 * ε := by
      rw [← Real.sqrt_mul (by positivity), show 2 * ε ^ 2 * 2 = (2 * ε) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hε_val : ε = 1 / 10000000 := by dsimp [ε]; norm_num
    calc ‖dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1) -
            gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)‖
        ≤ ((2 : ℝ) - 1) * Real.sqrt ((2 : ℝ) - 1) * 400 * hTilde *
            (2 * ε ^ 2 * Real.sqrt (2 * ε ^ 2)) * ‖ceData - ceRegForward uBar₀‖ := hlin
      _ = 400 * (hTilde * (2 * ε ^ 2 * Real.sqrt (2 * ε ^ 2))) * Real.sqrt 2 := by
            rw [hres_norm, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]; ring
      _ = 400 * (Real.sqrt (2 * ε ^ 2) * Real.sqrt 2) := by rw [hcancel]; ring
      _ = 400 * (2 * ε) := by rw [hprod]
      _ ≤ 1 / 10000 := by rw [hε_val]; norm_num
  have hu1_ge : (997 / 1000 : ℝ) ≤
      (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)).ofLp 0 := by
    have habs : |(dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)).ofLp 0 -
        (gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)).ofLp 0| ≤ 1 / 10000 := by
      have hcoord := PiLp.norm_apply_le
        (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1) -
          gaussNewtonStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)) (0 : Fin 1)
      simpa [Real.norm_eq_abs] using hcoord.trans hdiff1
    have hlow := (abs_le.mp habs).1
    rw [hGN1] at hlow
    linarith
  have hloss1_ge : (497 / 1000 : ℝ) ≤
      loss ceRegForward ceData (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)) -
        (1 / 2 : ℝ) := by
    rw [ce_loss_eq]
    nlinarith
  have hloss0_eq :
      loss ceRegForward ceData (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 0)) -
        (1 / 2 : ℝ) = 1 / 2 := by
    rw [hstep0, hu0_loss]; norm_num
  refine ⟨ceForward, 1, 0, ceHlin, 400, 1, 2, 1 / 4, 1, 1, 1 / 2, 2, p, uBar₀, τ₀,
    ce_hasBoundedHessian, ce_hasBoundedLinearizations, ce_isLSmooth, ce_satisfiesPL,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hτ₀_sum, hr, hP_pos, fun hle ↦ ?_⟩
  rw [integral_bernoulliMaskMeasure_one] at hle
  change (p : ℝ) *
      (loss ceRegForward ceData (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 1)) -
        1 / 2) +
    (1 - (p : ℝ)) *
      (loss ceRegForward ceData (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ (fun _ ↦ 0)) -
        1 / 2) ≤
    (1 - 2 * beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self (by decide) τ₀) hr 1 2 2 1 p +
        deltaN 2 400 2 1 1 ‖empCov τ₀ τ₀‖) * (loss ceRegForward ceData uBar₀ - 1 / 2) +
      deltaN 2 400 2 1 1 ‖empCov τ₀ τ₀‖ * (1 / 2) at hle
  rw [hloss0_eq, hβ₀_eq, hu0_loss] at hle
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  rw [hp_val] at hle
  linarith

end Counterexample

end Papers.arxiv_2308_16784
