module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multivariate Lamperti, Time-Rescaling, and Combined Transforms for Brownian Dynamics

Formalizes, under standard Lean axioms, multivariate Lamperti, time-rescaling, and combined
transforms for Brownian dynamics (`arXiv:2307.02913`).

## Main declarations

* `mvGeneralLampertiDrift`, `mvGeneralLamperti_isMultiLocalItoProcess`,
  `mvGeneralLamperti_generator`, `mvGeneralLamperti_paper_erratum_counterexample`: general
  multivariate Lamperti drift, Itô/generator intertwining, and $(RR^T)_{jj}$ counterexample.
* `mvLamperti_generator_intertwining`, `mvLamperti_isMultiLocalItoProcess`,
  `mvLamperti_diag_rescale_remark`, `mvLamperti_nondiag_const_counterexample`,
  `mvLamperti_nondiag_exp_counterexample`, `mvLamperti_sqrt_scaling_counterexample`,
  `mvLamperti_ergodic_theorem`: multivariate Lamperti theorem for invertible `R` and witnesses.
* `mvTimeRescaling_generator_intertwining`, `mvTimeRescaling_isMultiLocalItoProcess`,
  `mvTimeRescaling_ergodic_ratio_tendsto`, `mvTimeRescaling_ergodic_theorem`,
  `mvCombined_ergodic_theorem`, `mvCombined_generator_intertwining`,
  `mvCombined_isMultiLocalItoProcess`, `mvCombined_potential_typo_counterexample`,
  `mvNoDRD_frobenius_obstruction`, `mvNoDRD_paper_map_nonconst_diffusion`,
  `mvNoDRD_const_d_positive_counterexample`, `mvNoDRD_diag_R_positive`: multivariate
  time-rescaling, combined transforms, Frobenius obstruction, and boundary witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02913`): Section 2.2
(L111–140), Section 4 (`sec:MultivariateTheory`, L356–441), and Appendix `appdx:Proofs`
(L1199–1469).

## Formalization Notes

Disproves L138's omitted $(RR^T)_{jj}$ factor, `thm:MultivariateLamperti`'s `"iff R is diagonal"`
claim, extraneous $\sqrt{2kT}$ scaling (L367, L1421), L435/L1429 $D(Y)$ typo, and constant-$d_i$
edge case of `thm:NoDRDDiffusion`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators Topology NNReal ENNReal

namespace Papers.arxiv_2307_02913

/-! ### 1. Shared Coordinate Calculus, Matrix, and Itô Helpers -/

section SharedHelpers
variable {ι : Type*} [DecidableEq ι]
private lemma cp_comp_coord (j : ι) (g : ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    coordPartial i (fun z : ι → ℝ ↦ g (z j)) x = if j = i then deriv g (x j) else 0 := by
  rw [coordPartial_eq_deriv_update]; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
private lemma cp_const_mul (i : ι) (c : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun z ↦ c * F z) x = c * coordPartial i F x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]; exact deriv_const_mul_field c
private lemma lineDiffAt_of_diffAt [Finite ι] (i : ι) {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) : LineDifferentiableAt ℝ F x (Pi.single i 1) := by
  cases nonempty_fintype ι; exact hF.lineDifferentiableAt
private lemma cp_add [Finite ι] (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun z ↦ F z + G z) x = coordPartial i F x + coordPartial i G x :=
  vecFieldAct_add_of_lineDifferentiableAt (fun _ ↦ Pi.single i 1)
    (lineDiffAt_of_diffAt i hF) (lineDiffAt_of_diffAt i hG)
private lemma cp_sub [Finite ι] (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun z ↦ F z - G z) x = coordPartial i F x - coordPartial i G x := by
  cases nonempty_fintype ι
  rw [show (fun z ↦ F z - G z) = fun z ↦ F z + (-1 : ℝ) * G z by ext; ring,
    cp_add i hF ((differentiableAt_const (-1 : ℝ)).fun_mul hG), cp_const_mul]; ring
private lemma cp_mul [Finite ι] (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun z ↦ F z * G z) x =
      coordPartial i F x * G x + F x * coordPartial i G x :=
  vecFieldAct_mul_of_lineDifferentiableAt (fun _ ↦ Pi.single i 1)
    (lineDiffAt_of_diffAt i hF) (lineDiffAt_of_diffAt i hG)

private lemma cp_finsetSum [Finite ι] {κ : Type*} (s : Finset κ) (i : ι)
    {F : κ → (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial i (fun z ↦ ∑ k ∈ s, F k z) x = ∑ k ∈ s, coordPartial i (F k) x := by
  cases nonempty_fintype ι; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFs := fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    rw [show (fun z ↦ ∑ k ∈ insert a s, F k z) = fun z ↦ F a z + ∑ k ∈ s, F k z from
      funext fun _ ↦ Finset.sum_insert ha,
      cp_add i (hF a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hFs), ih hFs,
      Finset.sum_insert ha]

omit [DecidableEq ι] in
private lemma diff_comp_coord [Finite ι] {h : ℝ → ℝ} {x : ι → ℝ}
    (j : ι) (hh : DifferentiableAt ℝ h (x j)) :
    DifferentiableAt ℝ (fun z : ι → ℝ ↦ h (z j)) x := by
  cases nonempty_fintype ι
  exact DifferentiableAt.comp x hh (differentiableAt_pi.mp differentiableAt_id j)

private lemma cp_comp_scalar [Finite ι] (i : ι) {h : ℝ → ℝ} {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hh : DifferentiableAt ℝ h (F x)) (hF : DifferentiableAt ℝ F x) :
    coordPartial i (fun z ↦ h (F z)) x = deriv h (F x) * coordPartial i F x := by
  rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv]
  have h0 : x + (0 : ℝ) • Pi.single i (1 : ℝ) = x := by simp
  exact (deriv_comp (0 : ℝ) (h0.symm ▸ hh) (lineDiffAt_of_diffAt i hF)).trans (by rw [h0])

private lemma cp_comp_log [Finite ι] (i : ι) {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hFne : F x ≠ 0) :
    coordPartial i (fun z ↦ Real.log (F z)) x = coordPartial i F x / F x := by
  rw [cp_comp_scalar i (Real.differentiableAt_log hFne) hF, Real.deriv_log]; ring

private lemma cp_eq_fderiv [Finite ι] (i : ι) {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) : coordPartial i F x = fderiv ℝ F x (Pi.single i 1) := by
  cases nonempty_fintype ι; exact hF.lineDeriv_eq_fderiv

variable [Fintype ι]

private lemma diff_cp_of_c2 (j : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (coordPartial j f) := by
  rw [show coordPartial j f =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (fderiv ℝ f x) from
    funext fun x ↦ cp_eq_fderiv j (hf.differentiable two_ne_zero x)]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiable.comp
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)

private lemma cp_comm_of_c2 (i j : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    coordPartial i (coordPartial j f) x = coordPartial j (coordPartial i f) x := by
  have heq : ∀ a b : ι, coordPartial a (coordPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hfd : HasFDerivAt (fun z ↦ ev (fderiv ℝ f z)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x
        ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    rw [show coordPartial b f = fun z ↦ ev (fderiv ℝ f z) from
      funext fun z ↦ cp_eq_fderiv b (hf.differentiable two_ne_zero z),
      cp_eq_fderiv a hfd.differentiableAt, hfd.fderiv]; rfl
  rw [heq i j, heq j i, ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq]

private lemma cp_comp_map (i : ι) {G : (ι → ℝ) → ℝ} {Φ : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hG : DifferentiableAt ℝ G (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    coordPartial i (G ∘ Φ) x =
      ∑ k : ι, coordPartial i (fun z ↦ Φ z k) x * coordPartial k G (Φ x) := by
  have hv : fderiv ℝ Φ x (Pi.single i 1) =
      ∑ k : ι, (fderiv ℝ Φ x (Pi.single i 1) k) • Pi.single k (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  rw [cp_eq_fderiv i (hG.comp x hΦ), fderiv_comp x hG hΦ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, cp_eq_fderiv k hG]
  let hp := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k
  have hproj : HasFDerivAt (fun z ↦ Φ z k) (hp.comp (fderiv ℝ Φ x)) x :=
    hp.hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [cp_eq_fderiv i hproj.differentiableAt, hproj.fderiv]; rfl

omit [DecidableEq ι] in
private lemma diffAt_mulVec_coord (M : Matrix ι ι ℝ) (k : ι) (x : ι → ℝ) :
    DifferentiableAt ℝ (fun u : ι → ℝ ↦ M.mulVec u k) x := by
  classical
  exact (differentiableAt_pi.mp ((Matrix.toLin' M).toContinuousLinearMap.differentiable x)) k
private lemma cp_mulVec (M : Matrix ι ι ℝ) (i k : ι) (x : ι → ℝ) :
    coordPartial i (fun u : ι → ℝ ↦ M.mulVec u k) x = M k i := by
  rw [show (fun u : ι → ℝ ↦ M.mulVec u k) = fun u ↦ ∑ m : ι, M k m * u m from rfl,
    cp_finsetSum Finset.univ i fun m _ ↦ (differentiableAt_const (x := x) (M k m)).fun_mul
      (differentiableAt_pi.mp differentiableAt_id m)]
  simp_rw [cp_const_mul, coordPartial_eval]; simp
private lemma inv_mul_cancel_sum {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (i k : ι) :
    ∑ j : ι, R⁻¹ i j * R j k = if i = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (R.nonsing_inv_mul hR) i) k
private lemma mul_inv_cancel_sum {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (i k : ι) :
    ∑ j : ι, R i j * R⁻¹ j k = if i = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (R.mul_nonsing_inv hR) i) k
private lemma sum_inv_mul_RRt_weight {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (i : ι) (w : ι → ℝ) :
    ∑ j : ι, ∑ k : ι, R⁻¹ i j * (R * Rᵀ) j k * w k = ∑ k : ι, R k i * w k := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : (R⁻¹ * (R * Rᵀ)) i k = Rᵀ i k := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR, Matrix.one_mul]
  rw [← Finset.sum_mul]; simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrArg (· * w k) h
private lemma quad_inv_RRt_sum {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (m r : ι) :
    ∑ j : ι, ∑ k : ι, (R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j) = if r = m then 1 else 0 := by
  have h1 : ∀ j k, (R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j) =
      ∑ l : ι, (R⁻¹ r j * R j l) * (R⁻¹ m k * R k l) := fun j k ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.transpose_apply]; ring
  simp_rw [h1]
  have hswap : ∑ j : ι, ∑ k : ι, ∑ l : ι, (R⁻¹ r j * R j l) * (R⁻¹ m k * R k l) =
      ∑ l : ι, (∑ j : ι, R⁻¹ r j * R j l) * (∑ k : ι, R⁻¹ m k * R k l) := by
    trans ∑ j : ι, ∑ l : ι, ∑ k : ι, (R⁻¹ r j * R j l) * (R⁻¹ m k * R k l)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]; simp_rw [inv_mul_cancel_sum hR]; simp [eq_comm]
omit [DecidableEq ι] in
private lemma sum4_swap_weight {A : ι → ι → ι → ι → ℝ} {H : ι → ι → ℝ} :
    ∑ j : ι, ∑ k : ι, ∑ m : ι, ∑ r : ι, A j k m r * H m r =
      ∑ m : ι, ∑ r : ι, (∑ j : ι, ∑ k : ι, A j k m r) * H m r := by
  have hstep : ∀ (B : ι → ι → ι → ℝ), ∑ k : ι, ∑ m : ι, ∑ r : ι, B k m r * H m r =
      ∑ m : ι, ∑ r : ι, (∑ k : ι, B k m r) * H m r := fun B ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  exact (Finset.sum_congr rfl fun j _ ↦ hstep (A j)).trans (hstep _)
omit [DecidableEq ι] in
private lemma mvDiagLeftMatrix_cov (σ : ι → ℝ → ℝ) (R : Matrix ι ι ℝ) (x : ι → ℝ) (j k : ι) :
    mvDiffusionTensor (mvDiagLeftMatrix σ R) x j k = σ j (x j) * σ k (x k) * (R * Rᵀ) j k := by
  rw [mvDiffusionTensor_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.transpose_apply, Matrix.transpose_apply, mvDiagLeftMatrix_apply,
      mvDiagLeftMatrix_apply]; ring
omit [DecidableEq ι] in
private lemma mvDiffusionTensor_smul (Dscalar : (ι → ℝ) → ℝ) (R : Matrix ι ι ℝ)
    (x : ι → ℝ) (j k : ι) :
    mvDiffusionTensor (fun z ↦ Dscalar z • R) x j k = Dscalar x ^ 2 * (R * Rᵀ) j k := by
  rw [mvDiffusionTensor_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_apply, smul_eq_mul, sq]
private lemma isUnit_det_one : IsUnit (1 : Matrix ι ι ℝ).det := by
  rw [Matrix.det_one]; exact isUnit_one
private lemma mvLampertiMap_one (d : ι → ℝ → ℝ) (x₀ : ι → ℝ) :
    mvLampertiMap d 1 x₀ = mvComponentLamperti d x₀ := by
  ext z m; simp [mvLampertiMap_apply, Matrix.one_apply]
private lemma mvLampertiInvMap_one (d : ι → ℝ → ℝ) (x₀ : ι → ℝ) :
    mvLampertiInvMap d 1 x₀ = mvComponentLampertiInv d x₀ := by
  ext y m; simp [mvLampertiInvMap_apply, Matrix.one_mulVec]

private lemma ito_finsetSum {κ α : Type*} [Fintype κ] (s : Finset α)
    {X : α → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : α → MultiWienerSpace κ → ℝ}
    {a : α → ℝ≥0 → MultiWienerSpace κ → ℝ} {b : α → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ j ∈ s, IsMultiLocalItoProcess (X j) (X₀ j) (a j) (b j)) :
    IsMultiLocalItoProcess (fun t ω ↦ ∑ j ∈ s, X j t ω) (fun ω ↦ ∑ j ∈ s, X₀ j ω)
      (fun t ω ↦ ∑ j ∈ s, a j t ω) (fun k t ω ↦ ∑ j ∈ s, b j k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (IsMultiLocalItoProcess.const (κ := κ) (ξ := fun _ ↦ (0 : ℝ)) stronglyMeasurable_const)
  | insert j s hj ih =>
    have hadd := (hX j (Finset.mem_insert_self j s)).add
      (ih fun m hm ↦ hX m (Finset.mem_insert_of_mem hm))
    rwa [show X j + (fun t ω ↦ ∑ m ∈ s, X m t ω) = fun t ω ↦ ∑ m ∈ insert j s, X m t ω by
        ext; simp [Pi.add_apply, Finset.sum_insert hj],
      show X₀ j + (fun ω ↦ ∑ m ∈ s, X₀ m ω) = fun ω ↦ ∑ m ∈ insert j s, X₀ m ω by
        ext; simp [Pi.add_apply, Finset.sum_insert hj],
      show a j + (fun t ω ↦ ∑ m ∈ s, a m t ω) = fun t ω ↦ ∑ m ∈ insert j s, a m t ω by
        ext; simp [Pi.add_apply, Finset.sum_insert hj],
      show (fun k t ω ↦ b j k t ω + ∑ m ∈ s, b m k t ω) =
        fun k t ω ↦ ∑ m ∈ insert j s, b m k t ω by ext; simp [Finset.sum_insert hj]] at hadd

private lemma hasDerivAt_lampertiInv_local {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ z, 0 < σ z) (x₀ x : ℝ) :
    HasDerivAt (lampertiInv σ x₀) (σ x) (lampertiTransform σ x₀ x) := by
  have h1 := (hasStrictDerivAt_lampertiTransform hσ.continuous hσ_pos x₀ x).to_local_left_inverse
    (one_div_ne_zero (hσ_pos x).ne') (Eventually.of_forall
      (Function.leftInverse_invFun (strictMono_lampertiTransform hσ hσ_pos x₀).injective))
  simpa [lampertiInv_def, one_div] using h1.hasDerivAt
omit [Fintype ι] [DecidableEq ι] in
private lemma mvCompInv_mvComp {d : ι → ℝ → ℝ} (hd : ∀ j, ContDiff ℝ 1 (d j))
    (hd_pos : ∀ j z, 0 < d j z) (x₀ x : ι → ℝ) :
    mvComponentLampertiInv d x₀ (mvComponentLamperti d x₀ x) = x :=
  funext fun j ↦ Function.leftInverse_invFun
    (strictMono_lampertiTransform (hd j) (hd_pos j) (x₀ j)).injective (x j)
omit [Fintype ι] [DecidableEq ι] in
private lemma mvComp_bijective {d : ι → ℝ → ℝ} (hd : ∀ i, ContDiff ℝ 1 (d i))
    (hd_pos : ∀ i z, 0 < d i z) (x₀ : ι → ℝ)
    (htop : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atTop atTop)
    (hbot : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atBot atBot) :
    Function.Injective (mvComponentLamperti d x₀) ∧
      Function.Surjective (mvComponentLamperti d x₀) :=
  ⟨fun _ _ h ↦ funext fun i ↦
    (strictMono_lampertiTransform (hd i) (hd_pos i) (x₀ i)).injective (congrFun h i),
   fun y ↦ by
    choose x hx using fun i ↦
      surjective_lampertiTransform (hd i) (hd_pos i) (htop i) (hbot i) (y i)
    exact ⟨x, funext hx⟩⟩
private lemma mulVec_mvLampertiMap {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (x₀ x : ι → ℝ) : R.mulVec (mvLampertiMap d R x₀ x) = mvComponentLamperti d x₀ x := by
  ext i; rw [Matrix.mulVec, dotProduct]; simp_rw [mvLampertiMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul, mul_inv_cancel_sum hR]; simp
private lemma mvLampertiInvMap_mvLampertiMap {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z) (x₀ x : ι → ℝ) :
    mvLampertiInvMap d R x₀ (mvLampertiMap d R x₀ x) = x := by
  ext j; rw [mvLampertiInvMap_apply, mulVec_mvLampertiMap hR x₀ x, mvCompInv_mvComp hd hd_pos x₀ x]
private lemma diffAt_mvLampertiInvMap_at {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z) (x₀ x : ι → ℝ) :
    DifferentiableAt ℝ (mvLampertiInvMap d R x₀) (mvLampertiMap d R x₀ x) := by
  rw [differentiableAt_pi]; intro k; refine DifferentiableAt.comp _ ?_ (diffAt_mulVec_coord R k _)
  rw [mulVec_mvLampertiMap hR, mvComponentLamperti_apply]
  exact (hasDerivAt_lampertiInv_local (hd k) (hd_pos k) (x₀ k) (x k)).differentiableAt
private lemma cp_mvLampertiInvMap_at {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z) (x₀ x : ι → ℝ) (i k : ι) :
    coordPartial i (fun y ↦ mvLampertiInvMap d R x₀ y k) (mvLampertiMap d R x₀ x) =
      d k (x k) * R k i := by
  let y := mvLampertiMap d R x₀ x
  have hinv : HasDerivAt (lampertiInv (d k) (x₀ k)) (d k (x k)) (R.mulVec y k) := by
    rw [mulVec_mvLampertiMap hR, mvComponentLamperti_apply]
    exact hasDerivAt_lampertiInv_local (hd k) (hd_pos k) (x₀ k) (x k)
  change coordPartial i (fun u ↦ lampertiInv (d k) (x₀ k) (R.mulVec u k)) y = _
  rw [cp_comp_scalar i hinv.differentiableAt (diffAt_mulVec_coord R k y), hinv.deriv, cp_mulVec]
private lemma diff_mvLampertiMap {d : ι → ℝ → ℝ} (R : Matrix ι ι ℝ)
    (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z) (x₀ : ι → ℝ) :
    Differentiable ℝ (mvLampertiMap d R x₀) := fun x ↦ by
  rw [differentiableAt_pi]; intro i
  exact DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const (x := x) (R⁻¹ i j)).fun_mul
    (diff_comp_coord j
      (hasDerivAt_lampertiTransform (hd j) (hd_pos j) (x₀ j) (x j)).differentiableAt)
private lemma cp_mvLampertiMap {d : ι → ℝ → ℝ} (R : Matrix ι ι ℝ)
    (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z) (x₀ x : ι → ℝ) (i j : ι) :
    coordPartial j (fun z ↦ mvLampertiMap d R x₀ z i) x = R⁻¹ i j / d j (x j) := by
  rw [show (fun z ↦ mvLampertiMap d R x₀ z i) =
      fun z ↦ ∑ m : ι, R⁻¹ i m * lampertiTransform (d m) (x₀ m) (z m) by
    ext z; simp [mvLampertiMap_apply, mvComponentLamperti_apply],
    cp_finsetSum Finset.univ j fun m _ ↦
      (differentiableAt_const (x := x) (R⁻¹ i m)).fun_mul (diff_comp_coord m
        (hasDerivAt_lampertiTransform (hd m) (hd_pos m) (x₀ m) (x m)).differentiableAt)]
  simp_rw [show ∀ m : ι,
      coordPartial j (fun z ↦ R⁻¹ i m * lampertiTransform (d m) (x₀ m) (z m)) x =
        if m = j then R⁻¹ i j / d j (x j) else 0 from fun m ↦ by
    rw [cp_const_mul, cp_comp_coord]; split_ifs with hmj <;> [subst hmj; ring]
    rw [deriv_lampertiTransform (hd m) (hd_pos m) (x₀ m) (x m)]; ring]; simp
end SharedHelpers

/-! ### 2. General Multivariate Lamperti Formula and Erratum -/

section GeneralMultivariateLamperti
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact drift of $Y = R^{-1}\phi(X)$ for $dX = f(X)\,dt + \mathrm{diag}(\sigma_j(X_j)) R\,dW$,
including the exact $(R R^T)_{jj}$ Itô second-derivative factor. -/
noncomputable def mvGeneralLampertiDrift (f : (ι → ℝ) → ι → ℝ) (σ : ι → ℝ → ℝ)
    (R : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, R⁻¹ i j * (f x j / σ j (x j) - (1 / 2 : ℝ) * (R * Rᵀ) j j * deriv (σ j) (x j))

/-- Pointwise evaluation of `mvGeneralLampertiDrift`. -/
@[simp, grind =] lemma mvGeneralLampertiDrift_apply (f : (ι → ℝ) → ι → ℝ) (σ : ι → ℝ → ℝ)
    (R : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    mvGeneralLampertiDrift f σ R x i = ∑ j : ι, R⁻¹ i j *
      (f x j / σ j (x j) - (1 / 2 : ℝ) * (R * Rᵀ) j j * deriv (σ j) (x j)) := by rfl

/-- General multivariate Lamperti theorem (`IsMultiLocalItoProcess` form). -/
theorem mvGeneralLamperti_isMultiLocalItoProcess
    {X : ℝ≥0 → MultiWienerSpace ι → ι → ℝ} {X₀ : MultiWienerSpace ι → ι → ℝ}
    {f : (ι → ℝ) → ι → ℝ} {σ : ι → ℝ → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsUnit R.det) (hσ : ∀ j, ContDiff ℝ 1 (σ j)) (hσ_pos : ∀ j z, 0 < σ j z) (x₀ : ι → ℝ)
    (hX : ∀ j : ι, IsMultiLocalItoProcess (fun t ω ↦ X t ω j) (fun ω ↦ X₀ ω j)
      (fun t ω ↦ f (X t ω) j) (fun k t ω ↦ σ j (X t ω j) * R j k)) (i : ι) :
    IsMultiLocalItoProcess (fun t ω ↦ mvLampertiMap σ R x₀ (X t ω) i)
      (fun ω ↦ mvLampertiMap σ R x₀ (X₀ ω) i)
      (fun t ω ↦ mvGeneralLampertiDrift f σ R (X t ω) i)
      (fun k _ _ ↦ if k = i then 1 else 0) := by
  have hsum := ito_finsetSum Finset.univ fun j _ ↦
    ((hX j).comp_contDiff (contDiff_lampertiTransform (hσ j) (hσ_pos j) (x₀ j))).smul (R⁻¹ i j)
  have haeq : (fun t ω ↦ ∑ j : ι, R⁻¹ i j *
      (deriv (lampertiTransform (σ j) (x₀ j)) (X t ω j) * f (X t ω) j +
        (1 / 2 : ℝ) * deriv (deriv (lampertiTransform (σ j) (x₀ j))) (X t ω j) *
          ∑ k : ι, (σ j (X t ω j) * R j k) ^ 2)) =
      fun t ω ↦ mvGeneralLampertiDrift f σ R (X t ω) i := by
    ext t ω; rw [mvGeneralLampertiDrift_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (R⁻¹ i j * ·) ?_
    rw [deriv_lampertiTransform (hσ j) (hσ_pos j) (x₀ j) (X t ω j),
      deriv_deriv_lampertiTransform (hσ j) (hσ_pos j) (x₀ j) (X t ω j),
      show ∑ k : ι, (σ j (X t ω j) * R j k) ^ 2 = σ j (X t ω j) ^ 2 * (R * Rᵀ) j j by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]; ring]
    field_simp [(hσ_pos j (X t ω j)).ne']; ring
  have hbeq : (fun (k : ι) (t : ℝ≥0) (ω : MultiWienerSpace ι) ↦ ∑ j : ι, R⁻¹ i j *
      (deriv (lampertiTransform (σ j) (x₀ j)) (X t ω j) * (σ j (X t ω j) * R j k))) =
      fun k _ _ ↦ if k = i then (1 : ℝ) else 0 := by
    ext k t ω
    simp_rw [show ∀ j : ι, R⁻¹ i j * (deriv (lampertiTransform (σ j) (x₀ j)) (X t ω j) *
        (σ j (X t ω j) * R j k)) = R⁻¹ i j * R j k from fun j ↦ by
      rw [deriv_lampertiTransform (hσ j) (hσ_pos j) (x₀ j) (X t ω j)]
      field_simp [(hσ_pos j (X t ω j)).ne'], inv_mul_cancel_sum hR, eq_comm]
  simpa only [mvLampertiMap_apply, mvComponentLamperti_apply, haeq, hbeq] using hsum

/-- General multivariate Lamperti generator intertwining: for $C^2$ observable $g$, the generator
on $g \circ (R^{-1}\phi)$ equals the unit-diffusion generator with drift
`mvGeneralLampertiDrift` at $Y = R^{-1}\phi(X)$. -/
theorem mvGeneralLamperti_generator
    (f : (ι → ℝ) → ι → ℝ) {σ : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} {bhat : (ι → ℝ) → ι → ℝ}
    {g : (ι → ℝ) → ℝ} (hR : IsUnit R.det) (hσ : ∀ j, ContDiff ℝ 1 (σ j))
    (hσ_pos : ∀ j z, 0 < σ j z) (hg : ContDiff ℝ 2 g) (x₀ x : ι → ℝ)
    (hbhat : ∀ i, bhat (mvLampertiMap σ R x₀ x) i = mvGeneralLampertiDrift f σ R x i) :
    multivariateDiffusionGenerator f (mvDiffusionTensor (mvDiagLeftMatrix σ R))
        (g ∘ mvLampertiMap σ R x₀) x =
      multivariateDiffusionGenerator bhat (fun _ ↦ 1) g (mvLampertiMap σ R x₀ x) := by
  let Φ := mvLampertiMap σ R x₀
  have hΦ_diff : Differentiable ℝ Φ := diff_mvLampertiMap R hσ hσ_pos x₀
  have hg2_diff := fun m ↦ diff_cp_of_c2 m hg
  have hfirst : ∀ j z, coordPartial j (g ∘ Φ) z =
      ∑ m : ι, (R⁻¹ m j / σ j (z j)) * coordPartial m g (Φ z) := fun j z ↦ by
    rw [cp_comp_map j (hg.differentiable two_ne_zero (Φ z)) (hΦ_diff z)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [cp_mvLampertiMap R hσ hσ_pos x₀ z m j]
  have hsecond : ∀ j k, coordPartial j (coordPartial k (g ∘ Φ)) x =
      (if k = j then ∑ m : ι, -(R⁻¹ m k * deriv (σ k) (x k) / σ k (x k) ^ 2) *
          coordPartial m g (Φ x) else 0) +
      ∑ m : ι, ∑ r : ι, (R⁻¹ m k / σ k (x k)) * (R⁻¹ r j / σ j (x j)) *
        coordPartial r (coordPartial m g) (Φ x) := fun j k ↦ by
    have hLdiff : ∀ m : ι, DifferentiableAt ℝ (fun z : ι → ℝ ↦ R⁻¹ m k / σ k (z k)) x := fun m ↦
      diff_comp_coord k ((differentiableAt_const (x := x k) (R⁻¹ m k)).fun_div
        ((hσ k).differentiable one_ne_zero (x k)) (hσ_pos k (x k)).ne')
    have hRdiff : ∀ m : ι, DifferentiableAt ℝ (fun z ↦ coordPartial m g (Φ z)) x :=
      fun m ↦ DifferentiableAt.comp x (hg2_diff m (Φ x)) (hΦ_diff x)
    rw [show coordPartial k (g ∘ Φ) =
        fun z ↦ ∑ m : ι, (R⁻¹ m k / σ k (z k)) * coordPartial m g (Φ z) from funext (hfirst k),
      cp_finsetSum Finset.univ j fun m _ ↦ (hLdiff m).fun_mul (hRdiff m)]
    have hstep : ∀ m : ι, coordPartial j
          (fun z ↦ (R⁻¹ m k / σ k (z k)) * coordPartial m g (Φ z)) x =
        (if k = j then -(R⁻¹ m k * deriv (σ k) (x k) / σ k (x k) ^ 2) * coordPartial m g (Φ x)
          else 0) +
        ∑ r : ι, (R⁻¹ m k / σ k (x k)) * (R⁻¹ r j / σ j (x j)) *
          coordPartial r (coordPartial m g) (Φ x) := fun m ↦ by
      rw [cp_mul j (hLdiff m) (hRdiff m)]
      have hL : coordPartial j (fun z : ι → ℝ ↦ R⁻¹ m k / σ k (z k)) x =
          if k = j then -(R⁻¹ m k * deriv (σ k) (x k) / σ k (x k) ^ 2) else 0 := by
        rw [show (fun z : ι → ℝ ↦ R⁻¹ m k / σ k (z k)) = fun z ↦ R⁻¹ m k * (σ k (z k))⁻¹ from
          funext fun _ ↦ div_eq_mul_inv _ _, cp_const_mul,
          cp_comp_coord (g := fun u ↦ (σ k u)⁻¹)]
        split_ifs with hkj <;> [subst hkj; ring]
        rw [(((hσ k).differentiable one_ne_zero (x k)).hasDerivAt.fun_inv
          (hσ_pos k (x k)).ne').deriv]; ring
      have hR' : coordPartial j (fun z ↦ coordPartial m g (Φ z)) x =
          ∑ r : ι, (R⁻¹ r j / σ j (x j)) * coordPartial r (coordPartial m g) (Φ x) := by
        change coordPartial j ((coordPartial m g) ∘ Φ) x = _
        rw [cp_comp_map j (hg2_diff m (Φ x)) (hΦ_diff x)]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [cp_mvLampertiMap R hσ hσ_pos x₀ x r j]
      rw [hL, hR', Finset.mul_sum]; congr 1; · split_ifs <;> ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_add_distrib]; congr 1; split_ifs <;> simp
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  have hdrift_part : ∑ j : ι, f x j * coordPartial j (g ∘ Φ) x =
      ∑ m : ι, (∑ j : ι, R⁻¹ m j * (f x j / σ j (x j))) * coordPartial m g (Φ x) := by
    simp_rw [hfirst, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsec_split : ∑ j : ι, ∑ k : ι, mvDiffusionTensor (mvDiagLeftMatrix σ R) x j k *
        coordPartial j (coordPartial k (g ∘ Φ)) x =
      (∑ m : ι, (∑ k : ι, -(R⁻¹ m k * (R * Rᵀ) k k * deriv (σ k) (x k))) *
        coordPartial m g (Φ x)) +
      ∑ r : ι, ∑ m : ι, (1 : Matrix ι ι ℝ) r m * coordPartial r (coordPartial m g) (Φ x) := by
    simp_rw [hsecond, mul_add, Finset.sum_add_distrib]; congr 1
    · have hdiag : ∀ j : ι, ∑ k : ι, mvDiffusionTensor (mvDiagLeftMatrix σ R) x j k *
          (if k = j then ∑ m : ι, -(R⁻¹ m k * deriv (σ k) (x k) / σ k (x k) ^ 2) *
            coordPartial m g (Φ x) else 0) =
          ∑ m : ι, -(R⁻¹ m j * (R * Rᵀ) j j * deriv (σ j) (x j)) *
            coordPartial m g (Φ x) := fun j ↦ by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
        simp only [↓reduceIte, mvDiagLeftMatrix_cov, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [(hσ_pos j (x j)).ne']
      simp_rw [hdiag]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    · have hinner : ∀ j k, mvDiffusionTensor (mvDiagLeftMatrix σ R) x j k *
          ∑ m : ι, ∑ r : ι, (R⁻¹ m k / σ k (x k)) * (R⁻¹ r j / σ j (x j)) *
            coordPartial r (coordPartial m g) (Φ x) =
          ∑ m : ι, ∑ r : ι, ((R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j)) *
            coordPartial r (coordPartial m g) (Φ x) := fun j k ↦ by
        rw [mvDiagLeftMatrix_cov, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          field_simp [(hσ_pos j (x j)).ne', (hσ_pos k (x k)).ne']
      simp_rw [hinner]; rw [sum4_swap_weight, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [quad_inv_RRt_sum hR m r, Matrix.one_apply]
  rw [hdrift_part, hsec_split]
  have hcomb : (∑ m : ι, (∑ j : ι, R⁻¹ m j * (f x j / σ j (x j))) * coordPartial m g (Φ x)) +
      (1 / 2 : ℝ) * ∑ m : ι, (∑ k : ι, -(R⁻¹ m k * (R * Rᵀ) k k * deriv (σ k) (x k))) *
        coordPartial m g (Φ x) = ∑ m : ι, bhat (Φ x) m * coordPartial m g (Φ x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hbhat m, mvGeneralLampertiDrift_apply]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← mul_assoc, show (1 / 2 : ℝ) * ∑ k : ι, -(R⁻¹ m k * (R * Rᵀ) k k * deriv (σ k) (x k)) =
        -∑ k : ι, R⁻¹ m k * ((1 / 2 : ℝ) * (R * Rᵀ) k k * deriv (σ k) (x k)) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, sub_mul]; ring
  linarith

/-- Erratum counterexample for the general multivariate Lamperti drift: omitting $(R R^T)_{00} = 4$
for $R = 2 I_1$, $\sigma_0 = \exp$, $f = 0$ gives $-\frac{1}{4}\exp(x_0)$ instead of
$-\exp(x_0)$. -/
theorem mvGeneralLamperti_paper_erratum_counterexample (x : Fin 1 → ℝ) :
    let R : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let σ : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp z
    let paperDrift : ℝ := ∑ j : Fin 1, R⁻¹ 0 j * (0 / σ j (x j) - (1 / 2 : ℝ) * deriv (σ j) (x j))
    IsUnit R.det ∧ mvGeneralLampertiDrift (fun _ _ ↦ 0) σ R x 0 = -Real.exp (x 0) ∧
      paperDrift = -(1 / 4 : ℝ) * Real.exp (x 0) ∧
      mvGeneralLampertiDrift (fun _ _ ↦ 0) σ R x 0 ≠ paperDrift := by
  intro R σ paperDrift
  have hR : IsUnit R.det := by
    rw [show R.det = 2 by simp [R]]; exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hinv : R⁻¹ 0 0 = (2 : ℝ)⁻¹ := by
    have hmul := inv_mul_cancel_sum hR 0 0
    simp only [Fin.sum_univ_one, ↓reduceIte, R, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hmul; linarith
  have hexact : mvGeneralLampertiDrift (fun _ _ ↦ 0) σ R x 0 = -Real.exp (x 0) := by
    rw [mvGeneralLampertiDrift_apply, Fin.sum_univ_one, hinv,
      show (R * Rᵀ) 0 0 = 4 by simp [R, Matrix.mul_apply]; norm_num,
      congrFun Real.deriv_exp (x 0)]; ring
  have hpaper : paperDrift = -(1 / 4 : ℝ) * Real.exp (x 0) := by
    dsimp only [paperDrift]; rw [Fin.sum_univ_one, hinv, congrFun Real.deriv_exp (x 0)]; ring
  exact ⟨hR, hexact, hpaper, by rw [hexact, hpaper]; linarith [Real.exp_pos (x 0)]⟩

end GeneralMultivariateLamperti

/-! ### 3. Multivariate Brownian Dynamics Lamperti Transform & Ergodicity -/

section MultivariateBrownianLamperti
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row divergence of $D(x) D(x)^T$ for $D(x)_{ij} = d_i(x_i) R_{ij}$. -/
theorem rowMatrixDiv_mvDiagLeftMatrix {d : ι → ℝ → ℝ} (R : Matrix ι ι ℝ)
    (hd : ∀ m, ContDiff ℝ 1 (d m)) (x : ι → ℝ) (j : ι) :
    rowMatrixDiv (mvDiffusionTensor (mvDiagLeftMatrix d R)) x j =
      (R * Rᵀ) j j * d j (x j) * deriv (d j) (x j) +
        d j (x j) * ∑ k : ι, (R * Rᵀ) j k * deriv (d k) (x k) := by
  rw [rowMatrixDiv_apply]
  have ht : ∀ k : ι, coordPartial k (fun z ↦ mvDiffusionTensor (mvDiagLeftMatrix d R) z j k) x =
      (if j = k then (R * Rᵀ) j j * d j (x j) * deriv (d j) (x j) else 0) +
        d j (x j) * ((R * Rᵀ) j k * deriv (d k) (x k)) := fun k ↦ by
    rw [show (fun z ↦ mvDiffusionTensor (mvDiagLeftMatrix d R) z j k) =
        fun z ↦ (R * Rᵀ) j k * (d j (z j) * d k (z k)) from
      funext fun z ↦ (mvDiagLeftMatrix_cov d R z j k).trans (by ring), cp_const_mul,
      cp_mul k (diff_comp_coord j ((hd j).differentiable one_ne_zero (x j)))
        (diff_comp_coord k ((hd k).differentiable one_ne_zero (x k))),
      cp_comp_coord, cp_comp_coord]
    simp only [↓reduceIte]; split_ifs with hjk <;> [subst hjk; skip] <;> ring
  simp_rw [ht, Finset.sum_add_distrib]; simp [Finset.mul_sum]

/-- Exact partial derivative of `mvLampertiPotential V d R kT x₀` at $y = R^{-1}\phi(x)$. -/
theorem coordPartial_mvLampertiPotential_at {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V)
    (hd : ∀ m, ContDiff ℝ 1 (d m)) (hd_pos : ∀ m z, 0 < d m z) (kT : ℝ) (x₀ x : ι → ℝ) (i : ι) :
    coordPartial i (mvLampertiPotential V d R kT x₀) (mvLampertiMap d R x₀ x) =
      ∑ k : ι, R k i * d k (x k) * coordPartial k V x -
        kT * ∑ k : ι, R k i * deriv (d k) (x k) := by
  let y := mvLampertiMap d R x₀ x
  have hinv_eq : mvLampertiInvMap d R x₀ y = x := mvLampertiInvMap_mvLampertiMap hR hd hd_pos x₀ x
  have hinv_diff := diffAt_mvLampertiInvMap_at hR hd hd_pos x₀ x
  have hV_at : DifferentiableAt ℝ V (mvLampertiInvMap d R x₀ y) := by
    rw [hinv_eq]; exact hV.differentiable one_ne_zero x
  have hdm : ∀ m : ι, DifferentiableAt ℝ (fun u ↦ d m (mvLampertiInvMap d R x₀ u m)) y := fun m ↦
    DifferentiableAt.comp y ((hd m).differentiable one_ne_zero (mvLampertiInvMap d R x₀ y m))
      ((differentiableAt_pi.mp hinv_diff) m)
  have hlog : ∀ m : ι,
      DifferentiableAt ℝ (fun u ↦ Real.log (d m (mvLampertiInvMap d R x₀ u m))) y := fun m ↦
    (hdm m).log (by rw [hinv_eq]; exact (hd_pos m (x m)).ne')
  have hVc : DifferentiableAt ℝ (fun u ↦ V (mvLampertiInvMap d R x₀ u)) y := hV_at.comp y hinv_diff
  have hlog_sum : DifferentiableAt ℝ
      (fun u ↦ kT * ∑ m : ι, Real.log (d m (mvLampertiInvMap d R x₀ u m))) y :=
    (differentiableAt_const (x := y) kT).fun_mul (DifferentiableAt.fun_sum fun m _ ↦ hlog m)
  rw [show mvLampertiPotential V d R kT x₀ = fun u ↦ V (mvLampertiInvMap d R x₀ u) -
        kT * ∑ m : ι, Real.log (d m (mvLampertiInvMap d R x₀ u m)) from
      funext fun u ↦ mvLampertiPotential_apply V d R kT x₀ u,
    cp_sub i hVc hlog_sum, cp_const_mul, cp_finsetSum Finset.univ i fun m _ ↦ hlog m]
  have hV_part : coordPartial i (fun u ↦ V (mvLampertiInvMap d R x₀ u)) y =
      ∑ k : ι, R k i * d k (x k) * coordPartial k V x := by
    change coordPartial i (V ∘ mvLampertiInvMap d R x₀) y = _
    rw [cp_comp_map i hV_at hinv_diff, hinv_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [cp_mvLampertiInvMap_at hR hd hd_pos x₀ x i k]; ring
  rw [hV_part]; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cp_comp_log i (hdm k) (by rw [hinv_eq]; exact (hd_pos k (x k)).ne'),
    cp_comp_scalar i ((hd k).differentiable one_ne_zero _) ((differentiableAt_pi.mp hinv_diff) k),
    hinv_eq, cp_mvLampertiInvMap_at hR hd hd_pos x₀ x i k]
  field_simp [(hd_pos k (x k)).ne']

/-- Core drift cancellation of the multivariate Lamperti transform for every invertible `R`. -/
theorem mvLamperti_drift_eq {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V) (hd : ∀ m, ContDiff ℝ 1 (d m))
    (hd_pos : ∀ m z, 0 < d m z) (kT : ℝ) (x₀ x : ι → ℝ) (i : ι) :
    ∑ j : ι, R⁻¹ i j * (mvBdDrift (mvDiagLeftMatrix d R) V kT x j / d j (x j) -
        kT * (R * Rᵀ) j j * deriv (d j) (x j)) =
      mvUnitBdDrift (mvLampertiPotential V d R kT x₀) (mvLampertiMap d R x₀ x) i := by
  rw [mvUnitBdDrift_apply, coordPartial_mvLampertiPotential_at hR hV hd hd_pos kT x₀ x i]
  have hterm : ∀ j : ι, R⁻¹ i j * (mvBdDrift (mvDiagLeftMatrix d R) V kT x j / d j (x j) -
        kT * (R * Rᵀ) j j * deriv (d j) (x j)) =
      -(∑ k : ι, R⁻¹ i j * (R * Rᵀ) j k * (d k (x k) * coordPartial k V x)) +
      kT * ∑ k : ι, R⁻¹ i j * (R * Rᵀ) j k * deriv (d k) (x k) := fun j ↦ by
    rw [mvBdDrift_apply, rowMatrixDiv_mvDiagLeftMatrix R hd x j]; simp_rw [mvDiagLeftMatrix_cov]
    have hne := (hd_pos j (x j)).ne'
    have hdiv : (-∑ k : ι, d j (x j) * d k (x k) * (R * Rᵀ) j k * coordPartial k V x +
          kT * ((R * Rᵀ) j j * d j (x j) * deriv (d j) (x j) +
            d j (x j) * ∑ k : ι, (R * Rᵀ) j k * deriv (d k) (x k))) / d j (x j) -
          kT * (R * Rᵀ) j j * deriv (d j) (x j) =
        -(∑ k : ι, (R * Rᵀ) j k * (d k (x k) * coordPartial k V x)) +
          kT * ∑ k : ι, (R * Rᵀ) j k * deriv (d k) (x k) := by
      rw [add_div, neg_div, Finset.sum_div,
        show ∑ k : ι, d j (x j) * d k (x k) * (R * Rᵀ) j k * coordPartial k V x / d j (x j) =
          ∑ k : ι, (R * Rᵀ) j k * (d k (x k) * coordPartial k V x) from
            Finset.sum_congr rfl fun _ _ ↦ by field_simp [hne]]
      have h1 : kT * ((R * Rᵀ) j j * d j (x j) * deriv (d j) (x j) +
            d j (x j) * ∑ k : ι, (R * Rᵀ) j k * deriv (d k) (x k)) / d j (x j) =
          kT * (R * Rᵀ) j j * deriv (d j) (x j) +
            kT * ∑ k : ι, (R * Rᵀ) j k * deriv (d k) (x k) := by field_simp [hne]
      linarith
    rw [hdiv, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_inv_mul_RRt_weight hR]
  rw [show ∑ k : ι, R k i * (d k (x k) * coordPartial k V x) =
      ∑ k : ι, R k i * d k (x k) * coordPartial k V x from Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Multivariate Lamperti generator intertwining for every invertible matrix `R`. -/
theorem mvLamperti_generator_intertwining {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    {R : Matrix ι ι ℝ} {g : (ι → ℝ) → ℝ} {kT : ℝ}
    (hR : IsUnit R.det) (hkT : 0 < kT) (hV : ContDiff ℝ 1 V) (hd : ∀ m, ContDiff ℝ 1 (d m))
    (hd_pos : ∀ m z, 0 < d m z) (hg : ContDiff ℝ 2 g) (x₀ x : ι → ℝ) :
    mvBdGenerator (mvDiagLeftMatrix d R) V kT (g ∘ mvLampertiMap d R x₀) x =
      mvBdGenerator (fun _ ↦ 1) (mvLampertiPotential V d R kT x₀) kT g
        (mvLampertiMap d R x₀ x) := by
  have hkT_ne : 2 * kT ≠ 0 := by positivity
  have hmul := congrArg ((2 * kT) * ·) <| mvGeneralLamperti_generator
    (fun z i ↦ (2 * kT)⁻¹ * mvBdDrift (mvDiagLeftMatrix d R) V kT z i)
    (bhat := fun y i ↦ (2 * kT)⁻¹ * mvUnitBdDrift (mvLampertiPotential V d R kT x₀) y i)
    hR hd hd_pos hg x₀ x fun i ↦ by
      rw [mvGeneralLampertiDrift_apply, ← mvLamperti_drift_eq hR hV hd hd_pos kT x₀ x i,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hkT_ne]
  rw [← multivariateDiffusionGenerator_smul_left, ← multivariateDiffusionGenerator_smul_left]
    at hmul
  rw [show (2 * kT) • (fun z i ↦ (2 * kT)⁻¹ * mvBdDrift (mvDiagLeftMatrix d R) V kT z i) =
        mvBdDrift (mvDiagLeftMatrix d R) V kT from
      funext fun _ ↦ funext fun _ ↦ mul_inv_cancel_left₀ hkT_ne _,
    show (2 * kT) • (fun y i ↦ (2 * kT)⁻¹ * mvUnitBdDrift (mvLampertiPotential V d R kT x₀) y i) =
        mvBdDrift (fun _ ↦ (1 : Matrix ι ι ℝ)) (mvLampertiPotential V d R kT x₀) kT from
      funext fun _ ↦ funext fun _ ↦
        (mul_inv_cancel_left₀ hkT_ne _).trans (mvBdDrift_one _ _ _ _).symm,
    show (2 * kT) • mvDiffusionTensor (mvDiagLeftMatrix d R) =
        mvBdCov (mvDiagLeftMatrix d R) kT by ext z i j; simp [mvBdCov_apply],
    show (2 * kT) • (fun _ : ι → ℝ ↦ (1 : Matrix ι ι ℝ)) =
        mvBdCov (fun _ ↦ (1 : Matrix ι ι ℝ)) kT by
      ext z i j; simp [mvBdCov_apply, mvDiffusionTensor_apply]] at hmul
  simpa only [mvBdGenerator_apply] using hmul

/-- Multivariate Lamperti `IsMultiLocalItoProcess` transfer for every invertible matrix `R`. -/
theorem mvLamperti_isMultiLocalItoProcess
    {X : ℝ≥0 → MultiWienerSpace ι → ι → ℝ} {X₀ : MultiWienerSpace ι → ι → ℝ}
    {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {R : Matrix ι ι ℝ} {kT : ℝ}
    (hR : IsUnit R.det) (hkT : 0 ≤ kT) (hV : ContDiff ℝ 1 V) (hd : ∀ j, ContDiff ℝ 1 (d j))
    (hd_pos : ∀ j z, 0 < d j z) (x₀ : ι → ℝ)
    (hX : ∀ j : ι, IsMultiLocalItoProcess (fun t ω ↦ X t ω j) (fun ω ↦ X₀ ω j)
      (fun t ω ↦ mvBdDrift (mvDiagLeftMatrix d R) V kT (X t ω) j)
      (fun k t ω ↦ mvBdVol (mvDiagLeftMatrix d R) kT (X t ω) j k)) (i : ι) :
    IsMultiLocalItoProcess (fun t ω ↦ mvLampertiMap d R x₀ (X t ω) i)
      (fun ω ↦ mvLampertiMap d R x₀ (X₀ ω) i)
      (fun t ω ↦ mvUnitBdDrift (mvLampertiPotential V d R kT x₀)
        (mvLampertiMap d R x₀ (X t ω)) i)
      (fun k _ _ ↦ if k = i then Real.sqrt (2 * kT) else 0) := by
  have hsum := ito_finsetSum Finset.univ fun j _ ↦
    ((hX j).comp_contDiff (contDiff_lampertiTransform (hd j) (hd_pos j) (x₀ j))).smul (R⁻¹ i j)
  have hsq2kT : Real.sqrt (2 * kT) ^ 2 = 2 * kT := Real.sq_sqrt (by positivity)
  have haeq : (fun t ω ↦ ∑ j : ι, R⁻¹ i j *
      (deriv (lampertiTransform (d j) (x₀ j)) (X t ω j) *
          mvBdDrift (mvDiagLeftMatrix d R) V kT (X t ω) j +
        (1 / 2 : ℝ) * deriv (deriv (lampertiTransform (d j) (x₀ j))) (X t ω j) *
          ∑ k : ι, (mvBdVol (mvDiagLeftMatrix d R) kT (X t ω) j k) ^ 2)) =
      fun t ω ↦ mvUnitBdDrift (mvLampertiPotential V d R kT x₀)
        (mvLampertiMap d R x₀ (X t ω)) i := by
    ext t ω; rw [← mvLamperti_drift_eq hR hV hd hd_pos kT x₀ (X t ω) i]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (R⁻¹ i j * ·) ?_
    rw [deriv_lampertiTransform (hd j) (hd_pos j) (x₀ j) (X t ω j),
      deriv_deriv_lampertiTransform (hd j) (hd_pos j) (x₀ j) (X t ω j),
      show ∑ k : ι, (mvBdVol (mvDiagLeftMatrix d R) kT (X t ω) j k) ^ 2 =
          2 * kT * d j (X t ω j) ^ 2 * (R * Rᵀ) j j by
        rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mvBdVol_apply, Matrix.smul_apply, smul_eq_mul, mvDiagLeftMatrix_apply,
          Matrix.transpose_apply, mul_pow, hsq2kT]; ring]
    field_simp [(hd_pos j (X t ω j)).ne']; ring
  have hbeq : (fun (k : ι) (t : ℝ≥0) (ω : MultiWienerSpace ι) ↦ ∑ j : ι, R⁻¹ i j *
      (deriv (lampertiTransform (d j) (x₀ j)) (X t ω j) *
        mvBdVol (mvDiagLeftMatrix d R) kT (X t ω) j k)) =
      fun k _ _ ↦ if k = i then Real.sqrt (2 * kT) else 0 := by
    ext k t ω
    simp_rw [show ∀ j : ι, R⁻¹ i j * (deriv (lampertiTransform (d j) (x₀ j)) (X t ω j) *
        mvBdVol (mvDiagLeftMatrix d R) kT (X t ω) j k) =
        Real.sqrt (2 * kT) * (R⁻¹ i j * R j k) from fun j ↦ by
      rw [deriv_lampertiTransform (hd j) (hd_pos j) (x₀ j) (X t ω j),
        mvBdVol_apply, Matrix.smul_apply, smul_eq_mul, mvDiagLeftMatrix_apply]
      field_simp [(hd_pos j (X t ω j)).ne'], ← Finset.mul_sum, inv_mul_cancel_sum hR]
    by_cases hik : k = i <;> [subst hik; skip] <;> simp [*, Ne.symm]
  simpa only [mvLampertiMap_apply, mvComponentLamperti_apply, haeq, hbeq] using hsum

/-- Diagonal rescaling invariance: absorbing positive diagonal $R = \mathrm{diag}(r)$ into
$\tilde{d}_i = r_i d_i$ preserves $D(X)$ and the Lamperti map while shifting `mvLampertiPotential`
by $-kT \sum_i \ln r_i$. -/
theorem mvLamperti_diag_rescale_remark {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hd_pos : ∀ i z, 0 < d i z) (kT : ℝ) (x₀ : ι → ℝ) :
    let R := Matrix.diagonal r
    let dtilde : ι → ℝ → ℝ := fun i z ↦ r i * d i z
    (mvDiagLeftMatrix d R = mvDiagLeftMatrix dtilde 1) ∧
    (mvLampertiMap d R x₀ = mvLampertiMap dtilde 1 x₀) ∧
    (∀ y, mvLampertiPotential V dtilde 1 kT x₀ y =
      mvLampertiPotential V d R kT x₀ y - kT * ∑ i : ι, Real.log (r i)) := by
  intro R dtilde
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  have hRinv : R⁻¹ = Matrix.diagonal (fun i ↦ (r i)⁻¹) := Matrix.inv_eq_left_inv <| by
    ext i j; simp only [R, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij <;> [subst hij; simp]; exact inv_mul_cancel₀ (hr_ne i)
  have hphi : ∀ z i, lampertiTransform (dtilde i) (x₀ i) z =
      (r i)⁻¹ * lampertiTransform (d i) (x₀ i) z := fun z i ↦ by
    rw [lampertiTransform_apply, lampertiTransform_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [dtilde]; rw [mul_inv, mul_comm]
  have hinv_eq : ∀ y, mvLampertiInvMap dtilde 1 x₀ y = mvLampertiInvMap d R x₀ y := fun y ↦ by
    ext i; rw [mvLampertiInvMap_apply, mvLampertiInvMap_apply, mvComponentLampertiInv_apply,
      mvComponentLampertiInv_apply, lampertiInv_apply, lampertiInv_apply, Matrix.one_mulVec,
      show R.mulVec y i = r i * y i by simp [R, Matrix.mulVec_diagonal]]
    have hpred : (fun z ↦ lampertiTransform (dtilde i) (x₀ i) z = y i) =
        fun z ↦ lampertiTransform (d i) (x₀ i) z = r i * y i := funext fun z ↦ propext <| by
      rw [hphi z i]; exact ⟨fun h ↦ by rw [← h, mul_inv_cancel_left₀ (hr_ne i)],
        fun h ↦ by rw [h, inv_mul_cancel_left₀ (hr_ne i)]⟩
    dsimp only [Function.invFun]
    exact congrArg (fun p : ℝ → Prop ↦ @dite _ (∃ z, p z) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ Classical.arbitrary ℝ)) hpred
  refine ⟨by ext x i j; simp only [mvDiagLeftMatrix_apply, R, dtilde, Matrix.diagonal_apply,
      Matrix.one_apply]; split_ifs <;> ring,
    by ext x i; rw [mvLampertiMap_apply, mvLampertiMap_apply, hRinv]
       simp [Matrix.diagonal_apply, Matrix.one_apply, mvComponentLamperti_apply, hphi],
    fun y ↦ ?_⟩
  rw [mvLampertiPotential_apply, mvLampertiPotential_apply, hinv_eq y,
    show ∑ i : ι, Real.log (dtilde i (mvLampertiInvMap d R x₀ y i)) =
        ∑ i : ι, Real.log (r i) + ∑ i : ι, Real.log (d i (mvLampertiInvMap d R x₀ y i)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Real.log_mul (hr_ne i) (hd_pos i _).ne']; ring

/-- Non-diagonal invertible $2 \times 2$ shear matrix
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
def upperShear2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
/-- Entry evaluation for `upperShear2`. -/
@[simp, grind =] lemma upperShear2_apply (i j : Fin 2) :
    upperShear2 i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := by rfl
/-- `upperShear2` has determinant $1$ and is not diagonal. -/
lemma upperShear2_det_and_not_isDiag : IsUnit upperShear2.det ∧ ¬ upperShear2.IsDiag :=
  ⟨by rw [show upperShear2.det = 1 by rw [Matrix.det_fin_two]; simp]; exact isUnit_one,
   fun h ↦ by have h01 := h (show (0 : Fin 2) ≠ 1 by decide); simp at h01⟩

/-- Non-diagonal Lamperti counterexample with constant scaling: `upperShear2` is non-diagonal and
invertible yet intertwines `mvBdGenerator (mvDiagLeftMatrix (fun _ _ ↦ 1) upperShear2)` to unit
diffusion. -/
theorem mvLamperti_nondiag_const_counterexample {V : (Fin 2 → ℝ) → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hV : ContDiff ℝ 1 V) (x₀ : Fin 2 → ℝ) :
    ¬ upperShear2.IsDiag ∧ IsUnit upperShear2.det ∧
      ∀ (g : (Fin 2 → ℝ) → ℝ), ContDiff ℝ 2 g → ∀ x : Fin 2 → ℝ,
        mvBdGenerator (mvDiagLeftMatrix (fun _ _ ↦ 1) upperShear2) V kT
            (g ∘ mvLampertiMap (fun _ _ ↦ 1) upperShear2 x₀) x =
          mvBdGenerator (fun _ ↦ 1)
            (mvLampertiPotential V (fun _ _ ↦ 1) upperShear2 kT x₀) kT g
            (mvLampertiMap (fun _ _ ↦ 1) upperShear2 x₀ x) :=
  ⟨upperShear2_det_and_not_isDiag.2, upperShear2_det_and_not_isDiag.1, fun _ hg x ↦
    mvLamperti_generator_intertwining upperShear2_det_and_not_isDiag.1 hkT hV
      (fun _ ↦ contDiff_const) (fun _ _ ↦ zero_lt_one) hg x₀ x⟩

/-- Non-diagonal Lamperti counterexample with non-constant scaling: `upperShear2` with
$d_0 = \exp$, $d_1 = 1$ still intertwines to unit-diffusion Brownian dynamics. -/
theorem mvLamperti_nondiag_exp_counterexample {V : (Fin 2 → ℝ) → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hV : ContDiff ℝ 1 V) (x₀ : Fin 2 → ℝ) :
    let d : Fin 2 → ℝ → ℝ := fun i z ↦ if i = 0 then Real.exp z else 1
    ¬ upperShear2.IsDiag ∧ IsUnit upperShear2.det ∧
      ∀ (g : (Fin 2 → ℝ) → ℝ), ContDiff ℝ 2 g → ∀ x : Fin 2 → ℝ,
        mvBdGenerator (mvDiagLeftMatrix d upperShear2) V kT
            (g ∘ mvLampertiMap d upperShear2 x₀) x =
          mvBdGenerator (fun _ ↦ 1) (mvLampertiPotential V d upperShear2 kT x₀) kT g
            (mvLampertiMap d upperShear2 x₀ x) := by
  intro d
  exact ⟨upperShear2_det_and_not_isDiag.2, upperShear2_det_and_not_isDiag.1, fun _ hg x ↦
    mvLamperti_generator_intertwining upperShear2_det_and_not_isDiag.1 hkT hV
      (fun i ↦ by fin_cases i
                  · simpa [d] using Real.contDiff_exp
                  · simpa [d] using contDiff_const)
      (fun i z ↦ by fin_cases i <;> [simpa [d] using Real.exp_pos z; simp [d]]) hg x₀ x⟩

/-- Scaling counterexample showing that multiplying the Lamperti coordinate by $\sqrt{2kT}$ gives
quadratic generator action $(2kT)^2$ instead of $2kT$ whenever $kT \ne 1/2$. -/
theorem mvLamperti_sqrt_scaling_counterexample {kT : ℝ} (hkT : 0 < kT) (hne : kT ≠ 1 / 2) :
    let scaledMap : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x i ↦ Real.sqrt (2 * kT) * x i
    mvBdGenerator (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) kT
        (fun x ↦ (scaledMap x 0) ^ 2) 0 = (2 * kT) ^ 2 ∧
      mvBdGenerator (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) kT
        (fun y ↦ (y 0) ^ 2) 0 = 2 * kT ∧ (2 * kT) ^ 2 ≠ 2 * kT := by
  intro scaledMap
  have hgen_y : mvBdGenerator (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) kT
      (fun y ↦ (y 0) ^ 2) 0 = 2 * kT := by
    rw [mvBdGenerator_apply, multivariateDiffusionGenerator_apply]
    simp only [Fin.sum_univ_one, mvBdDrift_one, mvUnitBdDrift_apply, coordPartial_const, neg_zero,
      zero_mul, zero_add, mvBdCov_apply, mvDiffusionTensor_apply, Matrix.transpose_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [show coordPartial (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ (y 0) ^ 2) = fun y ↦ 2 * y 0 by
        ext y; rw [cp_comp_coord (g := fun z : ℝ ↦ z ^ 2)]; simp [mul_comm],
      show coordPartial (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ 2 * y 0) 0 = 2 by
        rw [cp_const_mul, coordPartial_eval]; simp]; ring
  have hgen_scaled : mvBdGenerator (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) kT
      (fun x ↦ (scaledMap x 0) ^ 2) 0 = (2 * kT) ^ 2 := by
    rw [show (fun x : Fin 1 → ℝ ↦ (scaledMap x 0) ^ 2) = fun x ↦ (2 * kT) * (x 0) ^ 2 by
        ext x; dsimp only [scaledMap]; rw [mul_pow, Real.sq_sqrt (by positivity)],
      mvBdGenerator_apply, multivariateDiffusionGenerator_const_mul, ← mvBdGenerator_apply,
      hgen_y, sq]
  refine ⟨hgen_scaled, hgen_y, fun heq ↦ hne ?_⟩
  have h1 := mul_right_cancel₀ (by positivity : 2 * kT ≠ 0)
    (by linarith [sq (2 * kT)] : 2 * kT * (2 * kT) = 1 * (2 * kT)); linarith

end MultivariateBrownianLamperti

section MultivariateLampertiErgodicity
variable {ι : Type*} [Fintype ι]

/-- Jacobian determinant of `mvComponentLamperti d x₀`:
$|\det D\phi(x)| = \prod_i D_i(x_i)^{-1}$. -/
theorem mvComponentLamperti_abs_det_fderiv {d : ι → ℝ → ℝ}
    (hd : ∀ i, ContDiff ℝ 1 (d i)) (hd_pos : ∀ i z, 0 < d i z) (x₀ x : ι → ℝ) :
    let J : (ι → ℝ) →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i ↦
      (1 / d i (x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    HasFDerivAt (mvComponentLamperti d x₀) J x ∧ |J.det| = ∏ i : ι, (d i (x i))⁻¹ := by
  classical
  intro J
  have hfd : HasFDerivAt (mvComponentLamperti d x₀) J x := by
    rw [hasFDerivAt_pi]; intro i
    exact (((hasDerivAt_lampertiTransform (hd i) (hd_pos i) (x₀ i) (x i)).hasFDerivAt).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt).congr_fderiv
      (by ext v; simp [mul_comm])
  have hdet : J.det = ∏ i : ι, (d i (x i))⁻¹ := by
    change LinearMap.det (J : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = _
    rw [← LinearMap.det_toMatrix', show LinearMap.toMatrix' (J : (ι → ℝ) →ₗ[ℝ] ι → ℝ) =
        Matrix.diagonal (fun i ↦ (d i (x i))⁻¹) by
      ext i j; rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
      simp only [ContinuousLinearMap.coe_coe, J, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, one_div]
      split_ifs with hij <;> [subst hij; skip] <;> ring, Matrix.det_diagonal]
  exact ⟨hfd, by
    rw [hdet, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hd_pos i (x i)).le)]⟩

private lemma exp_mvLampertiPotential_mul_jac [DecidableEq ι] {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    {kT : ℝ} (hkT : 0 < kT) (hd : ∀ i, ContDiff ℝ 1 (d i)) (hd_pos : ∀ i z, 0 < d i z)
    (x₀ x : ι → ℝ) : (∏ i : ι, (d i (x i))⁻¹) *
      Real.exp (-((1 / kT) * mvLampertiPotential V d 1 kT x₀ (mvComponentLamperti d x₀ x))) =
      Real.exp (-((1 / kT) * V x)) := by
  rw [mvLampertiPotential_apply, mvLampertiInvMap_one, mvCompInv_mvComp hd hd_pos x₀ x,
    show -((1 / kT) * (V x - kT * ∑ i : ι, Real.log (d i (x i)))) =
      -((1 / kT) * V x) + ∑ i : ι, Real.log (d i (x i)) by field_simp [hkT.ne']; ring,
    Real.exp_add, Real.exp_sum,
    show ∏ i : ι, Real.exp (Real.log (d i (x i))) = ∏ i : ι, d i (x i) from
      Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hd_pos i (x i)),
    mul_left_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hd_pos i (x i)).ne', mul_one]

private lemma integral_mvComponentLamperti_cov {d : ι → ℝ → ℝ} (hd : ∀ i, ContDiff ℝ 1 (d i))
    (hd_pos : ∀ i z, 0 < d i z) (x₀ : ι → ℝ)
    (htop : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atTop atTop)
    (hbot : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atBot atBot) (g : (ι → ℝ) → ℝ) :
    ∫ y, g y = ∫ x, (∏ i : ι, (d i (x i))⁻¹) * g (mvComponentLamperti d x₀ x) := by
  obtain ⟨hinj, hsurj⟩ := mvComp_bijective hd hd_pos x₀ htop hbot
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure (ι → ℝ)))
    (s := Set.univ) (f := mvComponentLamperti d x₀) (f' := fun x ↦ ContinuousLinearMap.pi fun i ↦
      (1 / d i (x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
    MeasurableSet.univ
    (fun x _ ↦ (mvComponentLamperti_abs_det_fderiv hd hd_pos x₀ x).1.hasFDerivWithinAt)
    hinj.injOn g
  rw [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov; rw [hcov]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [smul_eq_mul, (mvComponentLamperti_abs_det_fderiv hd hd_pos x₀ x).2]

/-- Multivariate partition function invariance $Z = \hat{Z}$ under component-wise Lamperti
coordinates. -/
theorem mvLamperti_gibbsPartition_eq [DecidableEq ι] {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hd : ∀ i, ContDiff ℝ 1 (d i)) (hd_pos : ∀ i z, 0 < d i z) (x₀ : ι → ℝ)
    (htop : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atTop atTop)
    (hbot : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atBot atBot) :
    gibbsPartition volume (1 / kT) (mvLampertiPotential V d 1 kT x₀) =
      gibbsPartition volume (1 / kT) V := by
  rw [gibbsPartition_def, gibbsPartition_def,
    integral_mvComponentLamperti_cov hd hd_pos x₀ htop hbot]
  exact integral_congr_ae (.of_forall fun x ↦ exp_mvLampertiPotential_mul_jac hkT hd hd_pos x₀ x)

/-- Multivariate Gibbs expectation change-of-variables under component-wise Lamperti
coordinates. -/
theorem mvLamperti_integral_mvGibbsMeasure_eq [DecidableEq ι] {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    {kT : ℝ} (hkT : 0 < kT) (hd : ∀ i, ContDiff ℝ 1 (d i)) (hd_pos : ∀ i z, 0 < d i z)
    (x₀ : ι → ℝ) (htop : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atTop atTop)
    (hbot : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atBot atBot) (f : (ι → ℝ) → ℝ) :
    ∫ y, f (mvComponentLampertiInv d x₀ y)
        ∂(mvGibbsMeasure (mvLampertiPotential V d 1 kT x₀) kT) =
      ∫ x, f x ∂(mvGibbsMeasure V kT) := by
  rw [mvGibbsMeasure_def, mvGibbsMeasure_def, integral_gibbsMeasure, integral_gibbsMeasure,
    mvLamperti_gibbsPartition_eq hkT hd hd_pos x₀ htop hbot,
    integral_mvComponentLamperti_cov hd hd_pos x₀ htop hbot]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [smul_eq_mul, smul_eq_mul, mvCompInv_mvComp hd hd_pos x₀ x,
    ← exp_mvLampertiPotential_mul_jac hkT hd hd_pos x₀ x]; ring

/-- Multivariate Lamperti ergodic transfer relating time averages of $f \circ \phi^{-1}(Y_t)$ to
$\mathbb{E}_{\mu_V}[f]$. -/
theorem mvLamperti_ergodic_theorem [DecidableEq ι] {V : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hd : ∀ i, ContDiff ℝ 1 (d i)) (hd_pos : ∀ i z, 0 < d i z) (x₀ : ι → ℝ)
    (htop : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atTop atTop)
    (hbot : ∀ i, Tendsto (lampertiTransform (d i) (x₀ i)) atBot atBot)
    (f : (ι → ℝ) → ℝ) (Y : ℝ → ι → ℝ)
    (herg : Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, f (mvComponentLampertiInv d x₀ (Y t)))
      atTop (𝓝 (∫ y, f (mvComponentLampertiInv d x₀ y)
        ∂(mvGibbsMeasure (mvLampertiPotential V d 1 kT x₀) kT)))) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, f (mvComponentLampertiInv d x₀ (Y t)))
      atTop (𝓝 (∫ x, f x ∂(mvGibbsMeasure V kT))) := by
  rwa [mvLamperti_integral_mvGibbsMeasure_eq hkT hd hd_pos x₀ htop hbot f] at herg
end MultivariateLampertiErgodicity

/-! ### 4. Multivariate Time-Rescaling Transform, Clock, and Ergodicity -/

section MultivariateTimeRescaling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma rowMatrixDiv_smul_matrix {Dscalar : (ι → ℝ) → ℝ} (R : Matrix ι ι ℝ)
    (hD : ContDiff ℝ 1 Dscalar) (x : ι → ℝ) (j : ι) :
    rowMatrixDiv (mvDiffusionTensor (fun z ↦ Dscalar z • R)) x j =
      2 * Dscalar x * ∑ k : ι, (R * Rᵀ) j k * coordPartial k Dscalar x := by
  rw [rowMatrixDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun z ↦ mvDiffusionTensor (fun w ↦ Dscalar w • R) z j k) =
      fun z ↦ (R * Rᵀ) j k * (Dscalar z * Dscalar z) from
    funext fun z ↦ (mvDiffusionTensor_smul Dscalar R z j k).trans (by ring), cp_const_mul,
    cp_mul k (hD.differentiable one_ne_zero x) (hD.differentiable one_ne_zero x)]; ring

/-- Exact partial derivative of `mvTimeRescaledPotential V Dscalar R kT` at $y = R^{-1} x$. -/
theorem coordPartial_mvTimeRescaledPotential_at {V Dscalar : (ι → ℝ) → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (kT : ℝ) (x : ι → ℝ) (i : ι) :
    coordPartial i (mvTimeRescaledPotential V Dscalar R kT) (R⁻¹.mulVec x) =
      ∑ k : ι, R k i * coordPartial k V x -
        2 * kT * ∑ k : ι, R k i * (coordPartial k Dscalar x / Dscalar x) := by
  let y := R⁻¹.mulVec x
  have hRy : R.mulVec y = x := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec]
  have hlin : Differentiable ℝ (fun u : ι → ℝ ↦ R.mulVec u) :=
    (Matrix.toLin' R).toContinuousLinearMap.differentiable
  have hV_at : DifferentiableAt ℝ V (R.mulVec y) :=
    hRy ▸ hV.differentiable one_ne_zero x
  have hD_at : DifferentiableAt ℝ Dscalar (R.mulVec y) := by
    rw [hRy]; exact hD.differentiable one_ne_zero x
  have hVc : DifferentiableAt ℝ (fun u ↦ V (R.mulVec u)) y := hV_at.comp y (hlin y)
  have hDc : DifferentiableAt ℝ (fun u ↦ Dscalar (R.mulVec u)) y := hD_at.comp y (hlin y)
  have hDne : Dscalar (R.mulVec y) ≠ 0 := by rw [hRy]; exact (hD_pos x).ne'
  rw [show mvTimeRescaledPotential V Dscalar R kT =
        fun u ↦ V (R.mulVec u) - (2 * kT) * Real.log (Dscalar (R.mulVec u)) from
      funext fun u ↦ mvTimeRescaledPotential_apply V Dscalar R kT u,
    cp_sub i hVc ((differentiableAt_const (x := y) (2 * kT)).fun_mul (hDc.log hDne)),
    cp_const_mul, cp_comp_log i hDc hDne, hRy]
  have hcomp : ∀ {F : (ι → ℝ) → ℝ}, DifferentiableAt ℝ F (R.mulVec y) →
      coordPartial i (fun u ↦ F (R.mulVec u)) y = ∑ k : ι, R k i * coordPartial k F x := fun hF ↦ by
    change coordPartial i (_ ∘ fun u ↦ R.mulVec u) y = _
    rw [cp_comp_map i hF (hlin y), hRy]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [cp_mulVec R i k y]
  rw [hcomp hV_at, hcomp hD_at, Finset.sum_div]
  exact congrArg (∑ k : ι, R k i * coordPartial k V x - ·)
    (congrArg ((2 * kT) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Exact drift identity for multivariate time rescaling. -/
theorem mvTimeRescaling_drift_eq {V Dscalar : (ι → ℝ) → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (kT : ℝ) (x : ι → ℝ) (i : ι) :
    (Dscalar x ^ 2)⁻¹ * ∑ j : ι, R⁻¹ i j * mvBdDrift (fun z ↦ Dscalar z • R) V kT x j =
      mvUnitBdDrift (mvTimeRescaledPotential V Dscalar R kT) (R⁻¹.mulVec x) i := by
  rw [mvUnitBdDrift_apply, coordPartial_mvTimeRescaledPotential_at hR hV hD hD_pos kT x i]
  have ht : ∀ j : ι, R⁻¹ i j * mvBdDrift (fun z ↦ Dscalar z • R) V kT x j =
      -(Dscalar x ^ 2 * ∑ k : ι, R⁻¹ i j * (R * Rᵀ) j k * coordPartial k V x) +
      2 * kT * Dscalar x * ∑ k : ι, R⁻¹ i j * (R * Rᵀ) j k * coordPartial k Dscalar x := fun j ↦ by
    rw [mvBdDrift_apply, rowMatrixDiv_smul_matrix R hD x j]; simp_rw [mvDiffusionTensor_smul]
    rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_inv_mul_RRt_weight hR]
  rw [show ∑ k : ι, R k i * (coordPartial k Dscalar x / Dscalar x) =
      (∑ k : ι, R k i * coordPartial k Dscalar x) / Dscalar x by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  field_simp [(hD_pos x).ne']; ring

/-- Multivariate time-rescaling generator intertwining for $D(x) = d(x) R$. -/
theorem mvTimeRescaling_generator_intertwining {V Dscalar : (ι → ℝ) → ℝ} {R : Matrix ι ι ℝ}
    {f : (ι → ℝ) → ℝ} (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (hf : ContDiff ℝ 2 f) (kT : ℝ) (x : ι → ℝ) :
    (Dscalar x ^ 2)⁻¹ * mvBdGenerator (fun z ↦ Dscalar z • R) V kT (f ∘ R⁻¹.mulVec) x =
      mvBdGenerator (fun _ ↦ 1) (mvTimeRescaledPotential V Dscalar R kT) kT f (R⁻¹.mulVec x) := by
  have hlin : Differentiable ℝ (fun u : ι → ℝ ↦ R⁻¹.mulVec u) :=
    (Matrix.toLin' R⁻¹).toContinuousLinearMap.differentiable
  have hfirst : ∀ j z, coordPartial j (f ∘ R⁻¹.mulVec) z =
      ∑ m : ι, R⁻¹ m j * coordPartial m f (R⁻¹.mulVec z) := fun j z ↦ by
    rw [cp_comp_map j (hf.differentiable two_ne_zero _) (hlin z)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [cp_mulVec R⁻¹ j m z]
  have hsecond : ∀ j k, coordPartial j (coordPartial k (f ∘ R⁻¹.mulVec)) x =
      ∑ m : ι, ∑ r : ι, R⁻¹ m k * R⁻¹ r j * coordPartial r (coordPartial m f) (R⁻¹.mulVec x) :=
    fun j k ↦ by
      have hd_m : ∀ m ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ
          (fun z : ι → ℝ ↦ R⁻¹ m k * coordPartial m f (R⁻¹.mulVec z)) x := fun m _ ↦
        (differentiableAt_const (x := x) (R⁻¹ m k)).fun_mul ((diff_cp_of_c2 m hf _).comp x (hlin x))
      rw [show coordPartial k (f ∘ R⁻¹.mulVec) =
          fun z ↦ ∑ m : ι, R⁻¹ m k * coordPartial m f (R⁻¹.mulVec z) from funext (hfirst k),
        cp_finsetSum Finset.univ j hd_m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [cp_const_mul]
      change R⁻¹ m k * coordPartial j ((coordPartial m f) ∘ R⁻¹.mulVec) x = _
      rw [cp_comp_map j (diff_cp_of_c2 m hf _) (hlin x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [cp_mulVec R⁻¹ j r x]; ring
  rw [mvBdGenerator_apply, mvBdGenerator_apply, multivariateDiffusionGenerator_apply,
    multivariateDiffusionGenerator_apply]
  have hdrift : (Dscalar x ^ 2)⁻¹ * ∑ j : ι, mvBdDrift (fun z ↦ Dscalar z • R) V kT x j *
        coordPartial j (f ∘ R⁻¹.mulVec) x =
      ∑ m : ι, mvBdDrift (fun _ ↦ 1) (mvTimeRescaledPotential V Dscalar R kT) kT
        (R⁻¹.mulVec x) m * coordPartial m f (R⁻¹.mulVec x) := by
    simp_rw [hfirst, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mvBdDrift_one, ← mvTimeRescaling_drift_eq hR hV hD hD_pos kT x m,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcov : (Dscalar x ^ 2)⁻¹ * ∑ j : ι, ∑ k : ι,
        mvBdCov (fun z ↦ Dscalar z • R) kT x j k *
          coordPartial j (coordPartial k (f ∘ R⁻¹.mulVec)) x =
      ∑ r : ι, ∑ m : ι, mvBdCov (fun _ ↦ (1 : Matrix ι ι ℝ)) kT (R⁻¹.mulVec x) r m *
        coordPartial r (coordPartial m f) (R⁻¹.mulVec x) := by
    have hexpand : ∀ j k, (Dscalar x ^ 2)⁻¹ * (mvBdCov (fun z ↦ Dscalar z • R) kT x j k *
          coordPartial j (coordPartial k (f ∘ R⁻¹.mulVec)) x) =
        ∑ m : ι, ∑ r : ι, (2 * kT * ((R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j))) *
          coordPartial r (coordPartial m f) (R⁻¹.mulVec x) := fun j k ↦ by
      rw [← mul_assoc, show (Dscalar x ^ 2)⁻¹ * mvBdCov (fun z ↦ Dscalar z • R) kT x j k =
          2 * kT * (R * Rᵀ) j k by
        rw [mvBdCov_apply, Matrix.smul_apply, smul_eq_mul, mvDiffusionTensor_smul]
        field_simp [(hD_pos x).ne'], hsecond j k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [Finset.mul_sum, hexpand]; rw [sum4_swap_weight, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ∑ j : ι, ∑ k : ι, 2 * kT * ((R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j)) =
        2 * kT * ∑ j : ι, ∑ k : ι, (R * Rᵀ) j k * (R⁻¹ m k * R⁻¹ r j) by
          simp_rw [← Finset.mul_sum],
      quad_inv_RRt_sum hR m r, mvBdCov_apply, mvDiffusionTensor_apply, Matrix.transpose_one,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [mul_add, hdrift, ← mul_assoc, mul_comm ((Dscalar x ^ 2)⁻¹) (1 / 2 : ℝ), mul_assoc, hcov]

/-- Multivariate time-rescaling `IsMultiLocalItoProcess` transfer under $Y_\tau = R^{-1} X_\tau$. -/
theorem mvTimeRescaling_isMultiLocalItoProcess
    {Xtau : ℝ≥0 → MultiWienerSpace ι → ι → ℝ} {X₀ : MultiWienerSpace ι → ι → ℝ}
    {V Dscalar : (ι → ℝ) → ℝ} {R : Matrix ι ι ℝ} {kT : ℝ}
    (hR : IsUnit R.det) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z)
    (hX : ∀ j : ι, IsMultiLocalItoProcess (fun τ ω ↦ Xtau τ ω j) (fun ω ↦ X₀ ω j)
      (fun τ ω ↦ (Dscalar (Xtau τ ω) ^ 2)⁻¹ *
        mvBdDrift (fun z ↦ Dscalar z • R) V kT (Xtau τ ω) j)
      (fun k _ _ ↦ Real.sqrt (2 * kT) * R j k)) (i : ι) :
    IsMultiLocalItoProcess (fun τ ω ↦ R⁻¹.mulVec (Xtau τ ω) i) (fun ω ↦ R⁻¹.mulVec (X₀ ω) i)
      (fun τ ω ↦ mvUnitBdDrift (mvTimeRescaledPotential V Dscalar R kT)
        (R⁻¹.mulVec (Xtau τ ω)) i)
      (fun k _ _ ↦ if k = i then Real.sqrt (2 * kT) else 0) := by
  have hsum := ito_finsetSum Finset.univ (fun j _ ↦ (hX j).smul (R⁻¹ i j))
  have haeq : (fun τ ω ↦ ∑ j : ι, R⁻¹ i j * ((Dscalar (Xtau τ ω) ^ 2)⁻¹ *
      mvBdDrift (fun z ↦ Dscalar z • R) V kT (Xtau τ ω) j)) =
      fun τ ω ↦ mvUnitBdDrift (mvTimeRescaledPotential V Dscalar R kT)
        (R⁻¹.mulVec (Xtau τ ω)) i := by
    ext τ ω; rw [← mvTimeRescaling_drift_eq hR hV hD hD_pos kT (Xtau τ ω) i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbeq : (fun (k : ι) (_ : ℝ≥0) (_ : MultiWienerSpace ι) ↦
      ∑ j : ι, R⁻¹ i j * (Real.sqrt (2 * kT) * R j k)) =
      fun k _ _ ↦ if k = i then Real.sqrt (2 * kT) else 0 := by
    ext k _ _; rw [show ∑ j : ι, R⁻¹ i j * (Real.sqrt (2 * kT) * R j k) =
        Real.sqrt (2 * kT) * ∑ j : ι, R⁻¹ i j * R j k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      inv_mul_cancel_sum hR]
    by_cases hik : k = i <;> [subst hik; skip] <;> simp [*, Ne.symm]
  rwa [show (fun τ ω ↦ ∑ j : ι, R⁻¹ i j * Xtau τ ω j) =
      fun τ ω ↦ R⁻¹.mulVec (Xtau τ ω) i from rfl,
    show (fun ω ↦ ∑ j : ι, R⁻¹ i j * X₀ ω j) = fun ω ↦ R⁻¹.mulVec (X₀ ω) i from rfl,
    haeq, hbeq] at hsum
end MultivariateTimeRescaling

section MultivariateClockAndErgodicity
variable {E : Type*}
/-- Multivariate physical time clock $t(\mathcal{T}) = \int_0^{\mathcal{T}} g(X_\tau)\,d\tau$. -/
noncomputable def mvTimeClock (g : E → ℝ) (xTau : ℝ → E) (𝒯 : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..𝒯, g (xTau τ)
lemma mvTimeClock_def (g : E → ℝ) (xTau : ℝ → E) :
    mvTimeClock g xTau = fun 𝒯 ↦ ∫ τ in (0 : ℝ)..𝒯, g (xTau τ) := by rfl
@[simp, grind =] lemma mvTimeClock_apply (g : E → ℝ) (xTau : ℝ → E) (𝒯 : ℝ) :
    mvTimeClock g xTau 𝒯 = ∫ τ in (0 : ℝ)..𝒯, g (xTau τ) := by rfl
lemma mvTimeClock_zero (g : E → ℝ) (xTau : ℝ → E) : mvTimeClock g xTau 0 = 0 := by
  simp [mvTimeClock_apply]
/-- Inverse clock $\tau(T) = \mathrm{invFunOn}\,t\,[0,\infty)\,T$. -/
noncomputable def mvTimeClockInv (g : E → ℝ) (xTau : ℝ → E) (T : ℝ) : ℝ :=
  Function.invFunOn (mvTimeClock g xTau) (Set.Ici 0) T
@[simp, grind =] lemma mvTimeClockInv_apply (g : E → ℝ) (xTau : ℝ → E) (T : ℝ) :
    mvTimeClockInv g xTau T = Function.invFunOn (mvTimeClock g xTau) (Set.Ici 0) T := by rfl

/-- Pathwise change-of-variables along `mvTimeClock` for $\mathcal{T} \ge 0$. -/
theorem integral_mvTimeClock_comp {g : E → ℝ} {xTau : ℝ → E} (f : E → ℝ)
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ)) {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯) :
    ∫ u in (0 : ℝ)..(mvTimeClock g xTau 𝒯), f (xTau (mvTimeClockInv g xTau u)) =
      ∫ τ in (0 : ℝ)..𝒯, f (xTau τ) * g (xTau τ) := by
  have hd : ∀ τ, HasDerivAt (mvTimeClock g xTau) (g (xTau τ)) τ := fun τ ↦ by
    rw [mvTimeClock_def]; exact (hcont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hmono : StrictMono (mvTimeClock g xTau) :=
    strictMono_of_deriv_pos fun τ ↦ by rw [(hd τ).deriv]; exact hpos τ
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 𝒯)
    (f := mvTimeClock g xTau) (f' := fun τ ↦ g (xTau τ))
    (g := fun u ↦ f (xTau (mvTimeClockInv g xTau u)))
    (continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).continuousAt).continuousOn
    (fun τ _ ↦ hd τ) fun τ _ ↦ (hpos τ).le
  rw [mvTimeClock_zero] at hcov; rw [← hcov]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le h𝒯] at hτ
  simp only [Function.comp_apply, mvTimeClockInv_apply,
    (hmono.injective.injOn (s := Set.Ici (0 : ℝ))).leftInvOn_invFunOn (Set.mem_Ici.mpr hτ.1)]

/-- Weighted ratio convergence from unweighted physical-time convergence when
$\int_0^{\mathcal{T}} g(X_\tau)\,d\tau \to \infty$. -/
theorem mvTimeRescaling_ergodic_ratio_tendsto {g : E → ℝ} {xTau : ℝ → E} (f : E → ℝ) {μ : ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    (htop : Tendsto (mvTimeClock g xTau) atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) *
      ∫ u in (0 : ℝ)..T, f (xTau (mvTimeClockInv g xTau u))) atTop (𝓝 μ)) :
    Tendsto (fun 𝒯 ↦ (∫ τ in (0 : ℝ)..𝒯, f (xTau τ) * g (xTau τ)) /
      (∫ τ in (0 : ℝ)..𝒯, g (xTau τ))) atTop (𝓝 μ) := by
  refine (herg.comp htop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with 𝒯 h𝒯; dsimp only [Function.comp_def]
  rw [integral_mvTimeClock_comp f hcont hpos h𝒯, ← mvTimeClock_apply]; ring

/-- Multivariate time-rescaling ergodic theorem transferring weighted $d(R Y_\tau)^{-2}$
averages to $\mathbb{E}_{\mu_V}[f]$. -/
theorem mvTimeRescaling_ergodic_theorem {ι : Type*} [Fintype ι]
    (V Dscalar : (ι → ℝ) → ℝ) (R : Matrix ι ι ℝ) (kT : ℝ) (f : (ι → ℝ) → ℝ) (Ytau : ℝ → ι → ℝ)
    (hcont : Continuous (fun τ ↦ (Dscalar (R.mulVec (Ytau τ)) ^ 2)⁻¹))
    (hpos : ∀ τ, 0 < (Dscalar (R.mulVec (Ytau τ)) ^ 2)⁻¹)
    (htop : Tendsto (mvTimeClock (fun z ↦ (Dscalar z ^ 2)⁻¹) (fun τ ↦ R.mulVec (Ytau τ)))
      atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) * ∫ u in (0 : ℝ)..T,
      f (R.mulVec (Ytau (mvTimeClockInv (fun z ↦ (Dscalar z ^ 2)⁻¹)
        (fun τ ↦ R.mulVec (Ytau τ)) u)))) atTop (𝓝 (∫ x, f x ∂(mvGibbsMeasure V kT)))) :
    Tendsto (fun 𝒯 ↦
      (∫ τ in (0 : ℝ)..𝒯, f (R.mulVec (Ytau τ)) * (Dscalar (R.mulVec (Ytau τ)) ^ 2)⁻¹) /
      (∫ τ in (0 : ℝ)..𝒯, (Dscalar (R.mulVec (Ytau τ)) ^ 2)⁻¹))
      atTop (𝓝 (∫ x, f x ∂(mvGibbsMeasure V kT))) :=
  mvTimeRescaling_ergodic_ratio_tendsto (g := fun z ↦ (Dscalar z ^ 2)⁻¹)
    (xTau := fun τ ↦ R.mulVec (Ytau τ)) f hcont hpos htop herg

/-- Combined transform ergodic theorem weighting `mvComponentLampertiInv` trajectories by
$d(\phi^{-1}(Y_\tau))^{-2}$. -/
theorem mvCombined_ergodic_theorem {ι : Type*} [Fintype ι]
    (V Dscalar : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ) (kT : ℝ) (x₀ : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (Ytau : ℝ → ι → ℝ)
    (hcont : Continuous (fun τ ↦ (Dscalar (mvComponentLampertiInv d x₀ (Ytau τ)) ^ 2)⁻¹))
    (hpos : ∀ τ, 0 < (Dscalar (mvComponentLampertiInv d x₀ (Ytau τ)) ^ 2)⁻¹)
    (htop : Tendsto (mvTimeClock (fun z ↦ (Dscalar z ^ 2)⁻¹)
      (fun τ ↦ mvComponentLampertiInv d x₀ (Ytau τ))) atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) * ∫ u in (0 : ℝ)..T,
      f (mvComponentLampertiInv d x₀ (Ytau (mvTimeClockInv (fun z ↦ (Dscalar z ^ 2)⁻¹)
        (fun τ ↦ mvComponentLampertiInv d x₀ (Ytau τ)) u))))
      atTop (𝓝 (∫ x, f x ∂(mvGibbsMeasure V kT)))) :
    Tendsto (fun 𝒯 ↦
      (∫ τ in (0 : ℝ)..𝒯, f (mvComponentLampertiInv d x₀ (Ytau τ)) *
        (Dscalar (mvComponentLampertiInv d x₀ (Ytau τ)) ^ 2)⁻¹) /
      (∫ τ in (0 : ℝ)..𝒯, (Dscalar (mvComponentLampertiInv d x₀ (Ytau τ)) ^ 2)⁻¹))
      atTop (𝓝 (∫ x, f x ∂(mvGibbsMeasure V kT))) :=
  mvTimeRescaling_ergodic_ratio_tendsto (g := fun z ↦ (Dscalar z ^ 2)⁻¹)
    (xTau := fun τ ↦ mvComponentLampertiInv d x₀ (Ytau τ)) f hcont hpos htop herg
end MultivariateClockAndErgodicity

/-! ### 5. Combined Transforms and Frobenius Obstruction -/

section CombinedTransforms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma cp_V_sub_logD {V Dscalar : (ι → ℝ) → ℝ}
    (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar) (hD_pos : ∀ z, 0 < Dscalar z)
    (kT : ℝ) (x : ι → ℝ) (j : ι) :
    coordPartial j (fun z ↦ V z - (2 * kT) * Real.log (Dscalar z)) x =
      coordPartial j V x - (2 * kT) * (coordPartial j Dscalar x / Dscalar x) := by
  have hDne := (hD_pos x).ne'
  rw [cp_sub j (hV.differentiable one_ne_zero x)
      ((differentiableAt_const (x := x) (2 * kT)).fun_mul
        ((hD.differentiable one_ne_zero x).log hDne)),
    cp_const_mul, cp_comp_log j (hD.differentiable one_ne_zero x) hDne]

/-- Exact coordinate partial derivative of `mvCombinedPotential` at $\phi(x)$. -/
theorem coordPartial_mvCombinedPotential_at {V Dscalar : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar) (hD_pos : ∀ z, 0 < Dscalar z)
    (hd : ∀ m, ContDiff ℝ 1 (d m)) (hd_pos : ∀ m z, 0 < d m z) (kT : ℝ) (x₀ x : ι → ℝ) (i : ι) :
    coordPartial i (mvCombinedPotential V Dscalar d kT x₀) (mvComponentLamperti d x₀ x) =
      d i (x i) * coordPartial i V x -
        2 * kT * (d i (x i) / Dscalar x) * coordPartial i Dscalar x - kT * deriv (d i) (x i) := by
  let V' : (ι → ℝ) → ℝ := fun z ↦ V z - (2 * kT) * Real.log (Dscalar z)
  have hV'_c1 : ContDiff ℝ 1 V' := hV.sub (contDiff_const.mul (hD.log fun z ↦ (hD_pos z).ne'))
  rw [show mvCombinedPotential V Dscalar d kT x₀ = mvLampertiPotential V' d 1 kT x₀ by
      ext y; rw [mvCombinedPotential_apply, mvLampertiPotential_apply, mvLampertiInvMap_one],
    ← mvLampertiMap_one,
    coordPartial_mvLampertiPotential_at isUnit_det_one hV'_c1 hd hd_pos kT x₀ x i]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, V', cp_V_sub_logD hV hD hD_pos kT x i]; ring

private lemma mvDiffusionTensor_combined_one (Dscalar : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ)
    (z : ι → ℝ) (j k : ι) :
    mvDiffusionTensor (mvCombinedMatrix Dscalar 1 d) z j k =
      if j = k then Dscalar z ^ 2 * d j (z j) ^ 2 else 0 := by
  rw [mvDiffusionTensor_apply, Matrix.mul_apply]
  have ht : ∀ l : ι, mvCombinedMatrix Dscalar 1 d z j l * (mvCombinedMatrix Dscalar 1 d z)ᵀ l k =
      if l = j then (if j = k then Dscalar z ^ 2 * d j (z j) ^ 2 else 0) else 0 := fun l ↦ by
    rw [Matrix.transpose_apply, mvCombinedMatrix_apply, mvCombinedMatrix_apply, Matrix.one_apply,
      Matrix.one_apply]
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte, eq_comm]; split_ifs with hjk <;> [subst hjk; skip] <;> ring
    · simp only [hlj, ↓reduceIte, Ne.symm hlj, mul_zero, zero_mul]
  simp_rw [ht]; simp

private lemma mvDiffusionTensor_diagLeft_one (d : ι → ℝ → ℝ) (z : ι → ℝ) (j k : ι) :
    mvDiffusionTensor (mvDiagLeftMatrix d 1) z j k = if j = k then d j (z j) ^ 2 else 0 := by
  rw [mvDiagLeftMatrix_cov, Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
  split_ifs with hjk <;> [subst hjk; skip] <;> ring

private lemma mvCombined_drift_eq_lamperti_shifted {V Dscalar : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar) (hD_pos : ∀ z, 0 < Dscalar z)
    (hd : ∀ m, ContDiff ℝ 1 (d m)) (kT : ℝ) (x : ι → ℝ) (j : ι) :
    (Dscalar x ^ 2)⁻¹ * mvBdDrift (mvCombinedMatrix Dscalar 1 d) V kT x j =
      mvBdDrift (mvDiagLeftMatrix d 1)
        (fun z ↦ V z - (2 * kT) * Real.log (Dscalar z)) kT x j := by
  have hdsq_p : coordPartial j (fun z : ι → ℝ ↦ d j (z j) ^ 2) x =
      2 * d j (x j) * deriv (d j) (x j) := by
    rw [cp_comp_coord (g := fun u : ℝ ↦ d j u ^ 2)]; simp only [↓reduceIte]
    exact (((hd j).differentiable one_ne_zero (x j)).hasDerivAt.pow 2).deriv.trans (by ring)
  have hdiv1 : rowMatrixDiv (mvDiffusionTensor (mvCombinedMatrix Dscalar 1 d)) x j =
      2 * Dscalar x * coordPartial j Dscalar x * d j (x j) ^ 2 +
        Dscalar x ^ 2 * (2 * d j (x j) * deriv (d j) (x j)) := by
    rw [rowMatrixDiv_apply]
    simp_rw [show ∀ k : ι, coordPartial k
          (fun z ↦ mvDiffusionTensor (mvCombinedMatrix Dscalar 1 d) z j k) x =
        if j = k then 2 * Dscalar x * coordPartial j Dscalar x * d j (x j) ^ 2 +
          Dscalar x ^ 2 * (2 * d j (x j) * deriv (d j) (x j)) else 0 from fun k ↦ by
      rw [show (fun z ↦ mvDiffusionTensor (mvCombinedMatrix Dscalar 1 d) z j k) =
          fun z ↦ if j = k then Dscalar z ^ 2 * d j (z j) ^ 2 else 0 from
        funext fun z ↦ mvDiffusionTensor_combined_one Dscalar d z j k]
      split_ifs with hjk <;> [subst hjk; simp]
      rw [cp_mul j ((hD.differentiable one_ne_zero x).fun_pow 2)
          ((diff_comp_coord j ((hd j).differentiable one_ne_zero (x j))).fun_pow 2), hdsq_p,
        show (fun z ↦ Dscalar z ^ 2) = fun z ↦ Dscalar z * Dscalar z from funext fun _ ↦ sq _,
        cp_mul j (hD.differentiable one_ne_zero x) (hD.differentiable one_ne_zero x)]; ring]; simp
  rw [mvBdDrift_apply, mvBdDrift_apply, hdiv1,
    show rowMatrixDiv (mvDiffusionTensor (mvDiagLeftMatrix d 1)) x j =
      2 * d j (x j) * deriv (d j) (x j) by
        rw [rowMatrixDiv_mvDiagLeftMatrix 1 hd x j]; simp [Matrix.one_apply]; ring]
  simp only [mvDiffusionTensor_combined_one, mvDiffusionTensor_diagLeft_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, cp_V_sub_logD hV hD hD_pos kT x j]
  field_simp [(hD_pos x).ne']; ring

/-- Combined transform generator intertwining for $D(x) = d(x)\,\mathrm{diag}(d_i(x_i))$. -/
theorem mvCombined_generator_intertwining {V Dscalar : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ}
    {f : (ι → ℝ) → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (hd : ∀ m, ContDiff ℝ 1 (d m)) (hd_pos : ∀ m z, 0 < d m z)
    (hf : ContDiff ℝ 2 f) (x₀ x : ι → ℝ) :
    (Dscalar x ^ 2)⁻¹ *
        mvBdGenerator (mvCombinedMatrix Dscalar 1 d) V kT (f ∘ mvComponentLamperti d x₀) x =
      mvBdGenerator (fun _ ↦ 1) (mvCombinedPotential V Dscalar d kT x₀) kT f
        (mvComponentLamperti d x₀ x) := by
  let V' : (ι → ℝ) → ℝ := fun z ↦ V z - (2 * kT) * Real.log (Dscalar z)
  have hV'_c1 : ContDiff ℝ 1 V' := hV.sub (contDiff_const.mul (hD.log fun z ↦ (hD_pos z).ne'))
  have hstep1 : (Dscalar x ^ 2)⁻¹ *
      mvBdGenerator (mvCombinedMatrix Dscalar 1 d) V kT (f ∘ mvComponentLamperti d x₀) x =
      mvBdGenerator (mvDiagLeftMatrix d 1) V' kT (f ∘ mvComponentLamperti d x₀) x := by
    rw [mvBdGenerator_apply, mvBdGenerator_apply, multivariateDiffusionGenerator_apply,
      multivariateDiffusionGenerator_apply, mul_add, Finset.mul_sum, ← mul_assoc,
      mul_comm ((Dscalar x ^ 2)⁻¹) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mvCombined_drift_eq_lamperti_shifted hV hD hD_pos hd kT x j]) ?_
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← mul_assoc]; congr 1
    rw [mvBdCov_apply, mvBdCov_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, mvDiffusionTensor_combined_one, mvDiffusionTensor_diagLeft_one]
    split_ifs <;> [field_simp [(hD_pos x).ne']; ring]
  rw [hstep1, show mvCombinedPotential V Dscalar d kT x₀ = mvLampertiPotential V' d 1 kT x₀ by
      ext y; rw [mvCombinedPotential_apply, mvLampertiPotential_apply, mvLampertiInvMap_one],
    ← mvLampertiMap_one]
  exact mvLamperti_generator_intertwining isUnit_det_one hkT hV'_c1 hd hd_pos hf x₀ x

/-- Combined transform `IsMultiLocalItoProcess` form for $D(x) = d(x)\,\mathrm{diag}(d_i(x_i))$. -/
theorem mvCombined_isMultiLocalItoProcess
    {Xtau : ℝ≥0 → MultiWienerSpace ι → ι → ℝ} {X₀ : MultiWienerSpace ι → ι → ℝ}
    {V Dscalar : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {kT : ℝ}
    (hkT : 0 ≤ kT) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (hd : ∀ j, ContDiff ℝ 1 (d j)) (hd_pos : ∀ j z, 0 < d j z)
    (x₀ : ι → ℝ)
    (hX : ∀ j : ι, IsMultiLocalItoProcess (fun τ ω ↦ Xtau τ ω j) (fun ω ↦ X₀ ω j)
      (fun τ ω ↦ (Dscalar (Xtau τ ω) ^ 2)⁻¹ *
        mvBdDrift (mvCombinedMatrix Dscalar 1 d) V kT (Xtau τ ω) j)
      (fun k τ ω ↦ mvBdVol (mvDiagLeftMatrix d 1) kT (Xtau τ ω) j k)) (i : ι) :
    IsMultiLocalItoProcess (fun τ ω ↦ mvComponentLamperti d x₀ (Xtau τ ω) i)
      (fun ω ↦ mvComponentLamperti d x₀ (X₀ ω) i)
      (fun τ ω ↦ mvUnitBdDrift (mvCombinedPotential V Dscalar d kT x₀)
        (mvComponentLamperti d x₀ (Xtau τ ω)) i)
      (fun k _ _ ↦ if k = i then Real.sqrt (2 * kT) else 0) := by
  let V' : (ι → ℝ) → ℝ := fun z ↦ V z - (2 * kT) * Real.log (Dscalar z)
  have hX' : ∀ j : ι, IsMultiLocalItoProcess (fun τ ω ↦ Xtau τ ω j) (fun ω ↦ X₀ ω j)
      (fun τ ω ↦ mvBdDrift (mvDiagLeftMatrix d 1) V' kT (Xtau τ ω) j)
      (fun k τ ω ↦ mvBdVol (mvDiagLeftMatrix d 1) kT (Xtau τ ω) j k) := fun j ↦ by
    have hXj := hX j
    rwa [show (fun τ ω ↦ (Dscalar (Xtau τ ω) ^ 2)⁻¹ *
          mvBdDrift (mvCombinedMatrix Dscalar 1 d) V kT (Xtau τ ω) j) =
        fun τ ω ↦ mvBdDrift (mvDiagLeftMatrix d 1) V' kT (Xtau τ ω) j from
      funext fun _ ↦ funext fun _ ↦ mvCombined_drift_eq_lamperti_shifted hV hD hD_pos hd kT _ j]
      at hXj
  have hres := mvLamperti_isMultiLocalItoProcess (R := (1 : Matrix ι ι ℝ)) isUnit_det_one hkT
    (hV.sub (contDiff_const.mul (hD.log fun z ↦ (hD_pos z).ne'))) hd hd_pos x₀ hX' i
  rwa [mvLampertiMap_one, show mvLampertiPotential V' d 1 kT x₀ =
      mvCombinedPotential V Dscalar d kT x₀ by
    ext; rw [mvCombinedPotential_apply, mvLampertiPotential_apply, mvLampertiInvMap_one]] at hres

/-- Witness distinguishing the exact `mvCombinedPotential` evaluating $d$ at $\phi^{-1}(y)$ from
evaluating $d$ directly at $y$. -/
theorem mvCombined_potential_typo_counterexample :
    let V : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0; let Dscalar : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (x 0)
    let d : Fin 1 → ℝ → ℝ := fun _ _ ↦ 2; let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let paperL1429 : ℝ := V (mvComponentLampertiInv d x₀ y) - 2 * 1 * Real.log (Dscalar y) -
        1 * ∑ i : Fin 1, Real.log (d i (mvComponentLampertiInv d x₀ y i))
    mvComponentLampertiInv d x₀ y 0 = 2 ∧
      mvCombinedPotential V Dscalar d 1 x₀ y = -4 - Real.log 2 ∧
      paperL1429 = -2 - Real.log 2 ∧ mvCombinedPotential V Dscalar d 1 x₀ y ≠ paperL1429 := by
  intro V Dscalar d x₀ y paperL1429
  have hinv_val : mvComponentLampertiInv d x₀ y 0 = 2 := by
    rw [mvComponentLampertiInv_apply, lampertiInv_apply,
      show lampertiTransform (d 0) (x₀ 0) = fun z ↦ z / 2 by
        ext z; rw [lampertiTransform_const]; simp [x₀],
      ← show (fun z : ℝ ↦ z / 2) 2 = y 0 by norm_num [y]]
    exact Function.leftInverse_invFun (fun _ _ h ↦ by linarith) 2
  have hexact : mvCombinedPotential V Dscalar d 1 x₀ y = -4 - Real.log 2 := by
    rw [mvCombinedPotential_apply, Fin.sum_univ_one]
    dsimp only [V, Dscalar, d]; rw [hinv_val, Real.log_exp]; ring
  have hpaper : paperL1429 = -2 - Real.log 2 := by
    dsimp only [paperL1429, V, Dscalar, d, y]; rw [Fin.sum_univ_one, Real.log_exp]; ring
  exact ⟨hinv_val, hexact, hpaper, by rw [hexact, hpaper]; linarith⟩

/-- Frobenius mixed-partial obstruction: if a $C^2$ map $\zeta$ satisfies
$D\zeta(x) R\,\mathrm{diag}(d(x)) = C$ for invertible $R, C$ and all $d_k'(x_k) \ne 0$, then
Schwarz symmetry of mixed partials forces $R^{-1}$ and hence $R$ to be diagonal. -/
theorem mvNoDRD_frobenius_obstruction {d : ι → ℝ → ℝ} {R C : Matrix ι ι ℝ}
    {ζ : (ι → ℝ) → ι → ℝ} (hR : IsUnit R.det) (hC : IsUnit C.det)
    (hd : ∀ k, ContDiff ℝ 1 (d k)) (hd_pos : ∀ k z, 0 < d k z) (hζ : ContDiff ℝ 2 ζ)
    (hflat : ∀ x i j, ∑ l : ι, coordPartial l (fun z ↦ ζ z i) x * (R l j * d j (x j)) = C i j)
    (x : ι → ℝ) (hd_deriv_ne : ∀ k, deriv (d k) (x k) ≠ 0) : R.IsDiag := by
  have hjac : ∀ i m z, coordPartial m (fun w ↦ ζ w i) z =
      ∑ k : ι, C i k * (d k (z k))⁻¹ * R⁻¹ k m := fun i m z ↦ by
    have h1 : ∑ k : ι, C i k * (d k (z k))⁻¹ * R⁻¹ k m =
        ∑ l : ι, coordPartial l (fun w ↦ ζ w i) z * (∑ k : ι, R l k * R⁻¹ k m) := by
      simp_rw [show ∀ k : ι, C i k * (d k (z k))⁻¹ =
          ∑ l : ι, coordPartial l (fun w ↦ ζ w i) z * R l k from fun k ↦ by
        rw [← hflat z i k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [(hd_pos k (z k)).ne'], Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_inv_cancel_sum hR] at h1; simpa using h1.symm
  have hmixed : ∀ i m r, coordPartial r (coordPartial m (fun w ↦ ζ w i)) x =
      -(C i r * (deriv (d r) (x r) / d r (x r) ^ 2) * R⁻¹ r m) := fun i m r ↦ by
    rw [show coordPartial m (fun w ↦ ζ w i) =
        fun z ↦ ∑ k : ι, (C i k * R⁻¹ k m) * (d k (z k))⁻¹ from
      funext fun z ↦ (hjac i m z).trans (Finset.sum_congr rfl fun _ _ ↦ by ring),
      cp_finsetSum Finset.univ r fun k _ ↦
        (differentiableAt_const (x := x) (C i k * R⁻¹ k m)).fun_mul
          ((diff_comp_coord k ((hd k).differentiable one_ne_zero (x k))).fun_inv
            (hd_pos k (x k)).ne')]
    simp_rw [show ∀ k : ι, coordPartial r (fun z : ι → ℝ ↦ (C i k * R⁻¹ k m) * (d k (z k))⁻¹) x =
        if k = r then -(C i r * (deriv (d r) (x r) / d r (x r) ^ 2) * R⁻¹ r m) else 0
      from fun k ↦ by
        rw [cp_const_mul, cp_comp_coord (g := fun u : ℝ ↦ (d k u)⁻¹)]
        split_ifs with hkr <;> [subst hkr; ring]
        rw [(((hd k).differentiable one_ne_zero (x k)).hasDerivAt.fun_inv
          (hd_pos k (x k)).ne').deriv]; ring]; simp
  have hRinv_diag : R⁻¹.IsDiag := fun k m hkm ↦ by
    have hmul := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
      congrArg (C⁻¹ k i * ·) (show C i k * (deriv (d k) (x k) / d k (x k) ^ 2) * R⁻¹ k m =
          C i m * (deriv (d m) (x m) / d m (x m) ^ 2) * R⁻¹ m k by
        have hs := cp_comm_of_c2 k m
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp hζ) x
        change coordPartial k (coordPartial m (fun w ↦ ζ w i)) x =
          coordPartial m (coordPartial k (fun w ↦ ζ w i)) x at hs
        rw [hmixed i m k, hmixed i k m] at hs; linarith)
    rw [show ∑ i : ι, C⁻¹ k i * (C i k * (deriv (d k) (x k) / d k (x k) ^ 2) * R⁻¹ k m) =
        (deriv (d k) (x k) / d k (x k) ^ 2) * R⁻¹ k m by
      simp_rw [show ∀ i, C⁻¹ k i * (C i k * (deriv (d k) (x k) / d k (x k) ^ 2) * R⁻¹ k m) =
          (C⁻¹ k i * C i k) * (deriv (d k) (x k) / d k (x k) ^ 2 * R⁻¹ k m) from fun _ ↦ by ring,
        ← Finset.sum_mul, inv_mul_cancel_sum hC]; simp,
      show ∑ i : ι, C⁻¹ k i * (C i m * (deriv (d m) (x m) / d m (x m) ^ 2) * R⁻¹ m k) = 0 by
      simp_rw [show ∀ i, C⁻¹ k i * (C i m * (deriv (d m) (x m) / d m (x m) ^ 2) * R⁻¹ m k) =
          (C⁻¹ k i * C i m) * (deriv (d m) (x m) / d m (x m) ^ 2 * R⁻¹ m k) from fun _ ↦ by ring,
        ← Finset.sum_mul, inv_mul_cancel_sum hC, ite_eq_right hkm, zero_mul]] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left
      (div_ne_zero (hd_deriv_ne k) (pow_ne_zero 2 (hd_pos k (x k)).ne'))
  intro i j hij
  have hrow : ∀ m, R⁻¹ i i * R i m = if i = m then 1 else 0 := fun m ↦ by
    have h := inv_mul_cancel_sum hR i m
    rwa [Finset.sum_eq_single i (fun k _ hki ↦ by rw [hRinv_diag (Ne.symm hki), zero_mul])
      (by simp)] at h
  exact (mul_eq_zero.mp (by simpa [hij] using hrow j)).resolve_left
    (left_ne_zero_of_mul_eq_one (by simpa using hrow i))

/-- Non-constant effective diffusion under $Z = \phi(R^{-1} X)$ for `upperShear2` and
$d_0 = \exp$, $d_1 = 1$. -/
theorem mvNoDRD_paper_map_nonconst_diffusion :
    let d : Fin 2 → ℝ → ℝ := fun i z ↦ if i = 0 then Real.exp z else 1
    let x₀ : Fin 2 → ℝ := fun _ ↦ 0
    let Z : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ mvComponentLamperti d x₀ (upperShear2⁻¹.mulVec x)
    let effVol : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun i j ↦
      ∑ l : Fin 2, coordPartial l (fun z ↦ Z z i) x * (upperShear2 l j * d j (x j))
    (∀ x, effVol x 0 0 = Real.exp (x 1)) ∧
      effVol (fun _ ↦ 0) 0 0 ≠ effVol (fun i ↦ if i = 1 then 1 else 0) 0 0 := by
  intro d x₀ Z effVol; have hR := upperShear2_det_and_not_isDiag.1
  have hinv_vals : upperShear2⁻¹ 0 0 = 1 ∧ upperShear2⁻¹ 0 1 = -1 := by
    have h00 := inv_mul_cancel_sum hR 0 0; have h01 := inv_mul_cancel_sum hR 0 1
    simp only [Fin.sum_univ_two, upperShear2_apply, ↓reduceIte, Fin.isValue] at h00 h01
    norm_num at h00 h01; exact ⟨by linarith, by linarith⟩
  have hZ0_p : ∀ x l, coordPartial l (fun z ↦ Z z 0) x =
      upperShear2⁻¹ 0 l / Real.exp (x 0 - x 1) := fun x l ↦ by
    have hd0 : ContDiff ℝ 1 (d 0) := by simpa [d] using Real.contDiff_exp
    have hd0_pos : ∀ z, 0 < d 0 z := fun z ↦ by simpa [d] using Real.exp_pos z
    change coordPartial l (fun z ↦ lampertiTransform (d 0) (x₀ 0) (upperShear2⁻¹.mulVec z 0)) x = _
    rw [cp_comp_scalar l (hasDerivAt_lampertiTransform hd0 hd0_pos (x₀ 0) _).differentiableAt
        (diffAt_mulVec_coord upperShear2⁻¹ 0 x),
      deriv_lampertiTransform hd0 hd0_pos (x₀ 0) _, cp_mulVec,
      show upperShear2⁻¹.mulVec x 0 = x 0 - x 1 by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv_vals.1, hinv_vals.2]; ring]
    simp only [d, ↓reduceIte]; ring
  have heff00 : ∀ x, effVol x 0 0 = Real.exp (x 1) := fun x ↦ by
    dsimp only [effVol]; rw [Matrix.of_apply, Fin.sum_univ_two, hZ0_p x 0, hZ0_p x 1,
      hinv_vals.1, hinv_vals.2]
    simp only [upperShear2_apply, ↓reduceIte, Fin.isValue, d, show ¬ ((1 : Fin 2) = 0) by decide,
      false_and, zero_mul, mul_zero, add_zero, one_mul, Real.exp_sub]
    field_simp [(Real.exp_pos (x 0)).ne', (Real.exp_pos (x 1)).ne']
  refine ⟨heff00, ?_⟩; rw [heff00, heff00]; simp only [↓reduceIte, Real.exp_zero]
  exact ne_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- Positive constant-$d_i$ boundary witness: when $d(x) \equiv 1$ and $d_i \equiv 1$, the
combined diffusion tensor with non-diagonal invertible `upperShear2` still reduces to unit
diffusion via $Y = R^{-1} X$. -/
theorem mvNoDRD_const_d_positive_counterexample {V : (Fin 2 → ℝ) → ℝ}
    (hV : ContDiff ℝ 1 V) (kT : ℝ) :
    ¬ upperShear2.IsDiag ∧ IsUnit upperShear2.det ∧
      ∀ (f : (Fin 2 → ℝ) → ℝ), ContDiff ℝ 2 f → ∀ x : Fin 2 → ℝ,
        mvBdGenerator (mvCombinedMatrix (fun _ ↦ 1) upperShear2 (fun _ _ ↦ 1)) V kT
            (f ∘ upperShear2⁻¹.mulVec) x =
          mvBdGenerator (fun _ ↦ 1) (fun y ↦ V (upperShear2.mulVec y)) kT f
            (upperShear2⁻¹.mulVec x) := by
  refine ⟨upperShear2_det_and_not_isDiag.2, upperShear2_det_and_not_isDiag.1, fun f hf x ↦ ?_⟩
  have h := mvTimeRescaling_generator_intertwining (Dscalar := fun _ ↦ 1)
    upperShear2_det_and_not_isDiag.1 hV contDiff_const (fun _ ↦ zero_lt_one) hf kT x
  simpa only [one_pow, inv_one, one_mul,
    show mvCombinedMatrix (fun _ ↦ 1) upperShear2 (fun _ _ ↦ 1) = fun _ ↦ (1 : ℝ) • upperShear2 by
      ext _ _ _; simp [mvCombinedMatrix_apply],
    show mvTimeRescaledPotential V (fun _ ↦ 1) upperShear2 kT =
        fun y ↦ V (upperShear2.mulVec y) by ext _; simp [mvTimeRescaledPotential_apply]] using h

/-- Positive diagonal-$R$ case: absorbing positive diagonal $R = \mathrm{diag}(r)$ into
$\tilde{d}_i = r_i d_i$ yields unit-diffusion Brownian dynamics via `mvCombinedPotential`. -/
theorem mvNoDRD_diag_R_positive {V Dscalar : (ι → ℝ) → ℝ} {d : ι → ℝ → ℝ} {r : ι → ℝ}
    {f : (ι → ℝ) → ℝ} {kT : ℝ}
    (hkT : 0 < kT) (hr : ∀ i, 0 < r i) (hV : ContDiff ℝ 1 V) (hD : ContDiff ℝ 1 Dscalar)
    (hD_pos : ∀ z, 0 < Dscalar z) (hd : ∀ m, ContDiff ℝ 1 (d m)) (hd_pos : ∀ m z, 0 < d m z)
    (hf : ContDiff ℝ 2 f) (x₀ x : ι → ℝ) :
    let dtilde : ι → ℝ → ℝ := fun i z ↦ r i * d i z
    (Dscalar x ^ 2)⁻¹ * mvBdGenerator (mvCombinedMatrix Dscalar (Matrix.diagonal r) d) V kT
          (f ∘ mvComponentLamperti dtilde x₀) x =
      mvBdGenerator (fun _ ↦ 1) (mvCombinedPotential V Dscalar dtilde kT x₀) kT f
        (mvComponentLamperti dtilde x₀ x) := by
  intro dtilde
  rw [show mvCombinedMatrix Dscalar (Matrix.diagonal r) d = mvCombinedMatrix Dscalar 1 dtilde by
    ext z i j; simp only [mvCombinedMatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, dtilde]
    split_ifs with hij <;> [subst hij; skip] <;> ring]
  exact mvCombined_generator_intertwining hkT hV hD hD_pos
    (fun m ↦ contDiff_const.mul (hd m)) (fun m z ↦ mul_pos (hr m) (hd_pos m z)) hf x₀ x
end CombinedTransforms
end Papers.arxiv_2307_02913
