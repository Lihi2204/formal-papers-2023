module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v1), https://arxiv.org/abs/2303.05607v1, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.SensitivityMatrix

import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Fiacco's Local KKT Solution Branch and Linear Predictor Error Bounds

Main sensitivity and linear-predictor results for Section II.A of `arXiv:2303.05607v1`:

1. **Fiacco (1976) Local KKT Solution Branch (`exists_local_kkt_branch`)**: under joint $C^2$
   regularity (`asm:TwiceDifferentiable`) and KKT + LICQ + SSOSC + strict complementarity
   (`asm:UniqueMinima`) at `(w₀, lam₀, mu₀, p₀)`, there exist open neighborhoods `U` of `p₀` and
   `V` of `ofPrimalDual A w₀ lam₀ mu₀` and a $C^1$ primal-dual branch `sStar` on `U` with exact
   strict Fréchet derivative `sensitivityMatrix P A w₀ lam₀ mu₀ p₀`, local uniqueness in `V`,
   constant active set `A`, persistence of KKT optimality, LICQ, strict complementarity, and SSOSC
   throughout `U`, strict and isolated local optimality on `U`, and a local Lipschitz bound
   `‖sStar p - sStar p₀‖ ≤ L_s * ‖p - p₀‖`.
2. **Theorem 1 (`\label{thm:DataAugment}`, `linearPredictor_eventually_norm_sub_le`,
   `linearPredictor_first_order_taylor`, `linearPredictor_quadratic_error_of_lipschitzDerivative`,
   `linearPredictor_action_error_le`)**:
   first-order Taylor asymptotic `\eqref{Eq:Taylor}`, quadratic error bound under Lipschitz
   derivative, and nonexpansive control action error bound.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v1`,
lines 193–246): `\label{asm:TwiceDifferentiable}`, Fiacco (1976)
local sensitivity branch (`exists_local_kkt_branch`), and `\label{thm:DataAugment}`,
`\eqref{Eq:Taylor}`. See `Papers/arxiv_2303_05607/README.md` for formalization notes.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Continuity of Partial Derivatives, Hessian Matrices, and Persistence of LICQ / SSOSC -/

section PersistenceHelpers
variable {n_w n_p n_c n_g : ℕ}

private noncomputable def stateWCLM' (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] EuclideanSpace ℝ (Fin n_w) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateW, map_add' := stateW_add, map_smul' := stateW_smul }

private noncomputable def stateLamCLM' (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] (Fin n_c → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateLam, map_add' := stateLam_add, map_smul' := stateLam_smul }

private noncomputable def stateMuACLM' (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] ({j : Fin n_g // j ∈ A} → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateMuA, map_add' := stateMuA_add, map_smul' := stateMuA_smul }

private lemma tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma sum_ofLp_smul_single' {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ r : Fin n, v.ofLp r • EuclideanSpace.single r (1 : ℝ) = v := by
  ext r; simp [Pi.single_apply]

private lemma fderiv_apply_eq_sum_coordDerivW' (φ : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w dw : EuclideanSpace ℝ (Fin n_w)) :
    fderiv ℝ φ w dw = ∑ r : Fin n_w, coordDerivW φ w r * dw.ofLp r := by
  conv_lhs => rw [← sum_ofLp_smul_single' dw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, coordDerivW_def, mul_comm]

private lemma fderiv_partialW_eq' {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p)} (hz : DifferentiableAt ℝ φ z)
    (v : EuclideanSpace ℝ (Fin n_w)) :
    fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 v = fderiv ℝ φ z (v, 0) := by
  have hcomp : HasFDerivAt (fun x ↦ φ (x, z.2))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ _ _)) z.1 :=
    hz.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

private lemma continuousAt_coordDerivW_joint
    {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hφ : ContDiffAt ℝ 2 φ (w₀, p₀)) (r : Fin n_w) :
    ContinuousAt (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      coordDerivW (fun x ↦ φ (x, z.2)) z.1 r) (w₀, p₀) := by
  have hev : (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      coordDerivW (fun x ↦ φ (x, z.2)) z.1 r) =ᶠ[𝓝 (w₀, p₀)]
      fun z ↦ fderiv ℝ φ z (EuclideanSpace.single r 1, 0) := by
    filter_upwards [(hφ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with z hz using fderiv_partialW_eq' hz (EuclideanSpace.single r 1)
  exact ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single r (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n_p)))).continuous.continuousAt
      |>.comp (hφ.fderiv_right (m := 1) (by norm_num)).continuousAt).congr hev.symm

private lemma hessianMatrix_partialW_eq
    {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} {p : EuclideanSpace ℝ (Fin n_p)}
    (hφ : ContDiffAt ℝ 2 φ (w, p)) (r s : Fin n_w) :
    Optimization.hessianMatrix (fun x ↦ φ (x, p)) w r s =
      fderiv ℝ (fderiv ℝ φ) (w, p) (EuclideanSpace.single s 1, 0)
        (EuclideanSpace.single r 1, 0) := by
  have hφw : ContDiffAt ℝ 2 (fun x ↦ φ (x, p)) w :=
    hφ.comp w (contDiffAt_id.prodMk contDiffAt_const)
  rw [← coordSecondDerivW_eq_hessianMatrix hφw r s, coordSecondDerivW_def]
  have hev : (fun y ↦ coordDerivW (fun x ↦ φ (x, p)) y r) =ᶠ[𝓝 w]
      fun y ↦ fderiv ℝ φ (y, p) (EuclideanSpace.single r 1, 0) := by
    have hnb := (continuous_id.prodMk continuous_const |>.tendsto w).eventually
      ((hφ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
    filter_upwards [hnb] with y hy using fderiv_partialW_eq' hy (EuclideanSpace.single r 1)
  rw [hev.fderiv_eq]
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n_w) ↦ (y, p))
      (ContinuousLinearMap.inl ℝ _ _) w := (hasFDerivAt_id w).prodMk (hasFDerivAt_const p w)
  have hd : HasFDerivAt (fun y ↦ fderiv ℝ φ (y, p) (EuclideanSpace.single r 1, 0))
      (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single r (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n_p)))).comp
        (fderiv ℝ (fderiv ℝ φ) (w, p))).comp (ContinuousLinearMap.inl ℝ _ _)) w :=
    (((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single r (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n_p)))).hasFDerivAt.comp (w, p)
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp w
        harg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd.fderiv]; rfl

private lemma continuousAt_hessianMatrix_partialW
    {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hφ : ContDiffAt ℝ 2 φ (w₀, p₀)) (r s : Fin n_w) :
    ContinuousAt (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      Optimization.hessianMatrix (fun x ↦ φ (x, z.2)) z.1 r s) (w₀, p₀) := by
  have hev : (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      Optimization.hessianMatrix (fun x ↦ φ (x, z.2)) z.1 r s) =ᶠ[𝓝 (w₀, p₀)]
      fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single s 1, 0)
        (EuclideanSpace.single r 1, 0) := by
    filter_upwards [hφ.eventually (by norm_num)] with z hz using hessianMatrix_partialW_eq hz r s
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) (w₀, p₀) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have h1 := (ContinuousLinearMap.apply ℝ
    (EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) →L[ℝ] ℝ)
    (EuclideanSpace.single s (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n_p)))).continuous.continuousAt
      |>.comp hcont2
  have h2 := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single r (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n_p)))).continuous.continuousAt
      |>.comp h1
  exact h2.congr hev.symm

private lemma hessianMatrix_lagrangian_eq_sum (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {p : EuclideanSpace ℝ (Fin n_p)} (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (hC2 : P.HasC2Regularity w p) (r s : Fin n_w) :
    Optimization.hessianMatrix (fun x ↦ P.lagrangian x p lam mu) w r s =
      Optimization.hessianMatrix (fun x ↦ P.obj x p) w r s +
      (∑ i : Fin n_c, lam i * Optimization.hessianMatrix (fun x ↦ P.eqCon i x p) w r s) +
      (∑ j : Fin n_g, mu j * Optimization.hessianMatrix (fun x ↦ P.ineqCon j x p) w r s) := by
  have ho := hC2.contDiffAt_obj_x; have he := hC2.contDiffAt_eqCon_x
  have hi := hC2.contDiffAt_ineqCon_x
  rw [Optimization.hessianMatrix_apply]
  have hev : (fun y ↦ fderiv ℝ (fun x ↦ P.lagrangian x p lam mu) y) =ᶠ[𝓝 w]
      fun y ↦ fderiv ℝ (fun x ↦ P.obj x p) y +
        (∑ i : Fin n_c, lam i • fderiv ℝ (fun x ↦ P.eqCon i x p) y) +
        (∑ j : Fin n_g, mu j • fderiv ℝ (fun x ↦ P.ineqCon j x p) y) := by
    filter_upwards
      [(ho.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
        Filter.eventually_all.2 fun i ↦
          ((he i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
        Filter.eventually_all.2 fun j ↦
          ((hi j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyo hye hyi
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hye i).hasFDerivAt.const_mul (lam i)
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hyi j).hasFDerivAt.const_mul (mu j)
    exact ((hyo.hasFDerivAt.fun_add h1).fun_add h2).fderiv
  rw [hev.fderiv_eq]
  have hd_o := ((ho.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_e := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.fun_const_smul (lam i)
  have hd_i := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (((hi j).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.fun_const_smul (mu j)
  rw [((hd_o.fun_add hd_e).fun_add hd_i).fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Optimization.hessianMatrix_apply]

/-- Active constraint Jacobian matrix `G(w, p)` with rows indexed by `Fin n_c ⊕ {j // j ∈ A}`. -/
private noncomputable def activeJacMat (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    Matrix (Fin n_c ⊕ {j : Fin n_g // j ∈ A}) (Fin n_w) ℝ :=
  Matrix.of fun row r ↦ match row with
    | Sum.inl i => coordDerivW (fun x ↦ P.eqCon i x p) w r
    | Sum.inr j => coordDerivW (fun x ↦ P.ineqCon j.1 x p) w r

private lemma activeJacMat_transpose_mulVec_eq_zero_iff (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p))
    (v : Fin n_c → ℝ) (u : Fin n_g → ℝ) (hu : ∀ j ∉ A, u j = 0) :
    (activeJacMat P A w p)ᵀ *ᵥ Sum.elim v (fun j : {j : Fin n_g // j ∈ A} ↦ u j.1) = 0 ↔
      (∑ i : Fin n_c, v i • fderiv ℝ (fun x ↦ P.eqCon i x p) w) +
        (∑ j : Fin n_g, u j • fderiv ℝ (fun x ↦ P.ineqCon j x p) w) = 0 := by
  have hrow : ∀ r : Fin n_w,
      ((activeJacMat P A w p)ᵀ *ᵥ Sum.elim v (fun j : {j : Fin n_g // j ∈ A} ↦ u j.1)) r =
        ((∑ i : Fin n_c, v i • fderiv ℝ (fun x ↦ P.eqCon i x p) w) +
          (∑ j : Fin n_g, u j • fderiv ℝ (fun x ↦ P.ineqCon j x p) w))
          (EuclideanSpace.single r 1) := by
    intro r
    simp only [mulVec, dotProduct, transpose_apply, activeJacMat, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul, ← coordDerivW_def]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n_g ↦ j ∈ A)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n_g ↦ j ∉ A),
          u j * coordDerivW (fun x ↦ P.ineqCon j x p) w r = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hu j (Finset.mem_filter.1 hj).2, zero_mul]
      rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter (fun j : Fin n_g ↦ j ∈ A))
        (p := fun j : Fin n_g ↦ j ∈ A) (fun _ ↦ Finset.mem_filter_univ _)]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro h
    ext dx; rw [← sum_ofLp_smul_single' dx, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, ← hrow r, congr_fun h r, Pi.zero_apply, smul_zero]
  · intro h; ext r; rw [hrow r, h, zero_apply, Pi.zero_apply]

private lemma eventually_hasLICQ_along (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A}
    (hC2 : P.HasC2Regularity w₀ p₀) (hA₀ : P.activeFinset w₀ p₀ = A) (hlicq₀ : P.HasLICQ w₀ p₀)
    (hs₀ : stateW (sStar p₀) = w₀) (hcont : ContinuousAt sStar p₀)
    (hevA : ∀ᶠ p in 𝓝 p₀, P.activeFinset (stateW (sStar p)) p = A) :
    ∀ᶠ p in 𝓝 p₀, P.HasLICQ (stateW (sStar p)) p := by
  let G : EuclideanSpace ℝ (Fin n_p) → Matrix (Fin n_c ⊕ {j : Fin n_g // j ∈ A}) (Fin n_w) ℝ :=
    fun p ↦ activeJacMat P A (stateW (sStar p)) p
  have hwp_cont : ContinuousAt (fun p ↦ (stateW (sStar p), p)) p₀ :=
    ((stateWCLM' A).continuous.continuousAt.comp hcont).prodMk continuousAt_id
  have hwp_val : (stateW (sStar p₀), p₀) = (w₀, p₀) := Prod.ext hs₀ rfl
  have hG_cont : ContinuousAt G p₀ := continuousAt_pi.2 fun row ↦ continuousAt_pi.2 fun r ↦ by
    rcases row with i | j
    · exact ContinuousAt.comp (f := fun p ↦ (stateW (sStar p), p))
        (by rw [hwp_val]; exact continuousAt_coordDerivW_joint (hC2.2.1 i) r) hwp_cont
    · exact ContinuousAt.comp (f := fun p ↦ (stateW (sStar p), p))
        (by rw [hwp_val]; exact continuousAt_coordDerivW_joint (hC2.2.2 j.1) r) hwp_cont
  have hGram_cont : ContinuousAt (fun p ↦ (G p * (G p)ᵀ).det) p₀ :=
    ((continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_det).continuousAt.comp hG_cont
  have hdet0 : (G p₀ * (G p₀)ᵀ).det ≠ 0 := by
    have hunit : IsUnit (G p₀ * (G p₀)ᵀ) := by
      rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hc
      have hdot : ((G p₀)ᵀ *ᵥ c) ⬝ᵥ ((G p₀)ᵀ *ᵥ c) = 0 := by
        have h1 : c ⬝ᵥ ((G p₀ * (G p₀)ᵀ) *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
        rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
      have hGc : (G p₀)ᵀ *ᵥ c = 0 := by
        ext r
        exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_self_nonneg (((G p₀)ᵀ *ᵥ c) k)).1 hdot r (Finset.mem_univ r))
      let v : Fin n_c → ℝ := c ∘ Sum.inl
      let u : Fin n_g → ℝ := fun j ↦ if hj : j ∈ A then c (Sum.inr ⟨j, hj⟩) else 0
      have hu : ∀ j ∉ A, u j = 0 := fun j hj ↦ dite_eq_right fun h ↦ absurd h hj
      have hc_eq : c = Sum.elim v (fun j : {j : Fin n_g // j ∈ A} ↦ u j.1) := by
        ext (i | j); · rfl
        · simp [u]
      rw [hc_eq] at hGc
      have hcomb := (activeJacMat_transpose_mulVec_eq_zero_iff P A w₀ p₀ v u hu).1
        (by simpa [G, hs₀] using hGc)
      obtain ⟨hv0, hu0⟩ := (Optimization.ParametricNLP.hasLICQ_iff_forall_sum_eq_zero P w₀ p₀).1
        hlicq₀ v u (fun j hj ↦ hu j (by rw [← hA₀, P.mem_activeFinset_iff]; exact hj)) hcomb
      rw [hc_eq]; ext (i | j)
      · exact congr_fun hv0 i
      · exact congr_fun hu0 j.1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  filter_upwards [hevA, hGram_cont.eventually_ne hdet0] with p hpA hdetp
  rw [ParametricNLP.hasLICQ_iff, Optimization.ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
  intro v u hu hcomb
  have huA : ∀ j ∉ A, u j = 0 :=
    fun j hj ↦ hu j (by rw [← hpA, P.mem_activeFinset_iff] at hj; exact hj)
  have hGt := (activeJacMat_transpose_mulVec_eq_zero_iff P A (stateW (sStar p)) p v u huA).2 hcomb
  let c := Sum.elim v (fun j : {j : Fin n_g // j ∈ A} ↦ u j.1)
  have hGc : (G p * (G p)ᵀ) *ᵥ c = 0 := by
    rw [← Matrix.mulVec_mulVec]; change G p *ᵥ ((activeJacMat P A (stateW (sStar p)) p)ᵀ *ᵥ c) = 0
    rw [hGt, Matrix.mulVec_zero]
  have hc0 : c = 0 := by
    have hinv := Matrix.nonsing_inv_mul (G p * (G p)ᵀ) (isUnit_iff_ne_zero.2 hdetp)
    calc c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((G p * (G p)ᵀ)⁻¹ * (G p * (G p)ᵀ)) *ᵥ c := by rw [hinv]
      _ = (G p * (G p)ᵀ)⁻¹ *ᵥ ((G p * (G p)ᵀ) *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGc, Matrix.mulVec_zero]
  refine ⟨funext fun i ↦ congr_fun hc0 (Sum.inl i), funext fun j ↦ ?_⟩
  by_cases hj : j ∈ A
  · exact congr_fun hc0 (Sum.inr ⟨j, hj⟩)
  · exact huA j hj

private lemma eventually_hasSSOSC_along (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ}
    {mu₀ : Fin n_g → ℝ} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A}
    (hC2 : P.HasC2Regularity w₀ p₀) (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hA₀ : P.activeFinset w₀ p₀ = A) (hs₀ : sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀)
    (hcont : ContinuousAt sStar p₀)
    (hev_base : ∀ᶠ p in 𝓝 p₀, P.HasC2Regularity (stateW (sStar p)) p ∧
      P.IsKKTPoint (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
      P.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
      P.activeFinset (stateW (sStar p)) p = A) :
    ∀ᶠ p in 𝓝 p₀, P.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p := by
  have hmu₀_eq : stateMu (sStar p₀) = mu₀ := by
    ext j; rw [hs₀]
    by_cases hj : j ∈ A
    · exact stateMu_ofPrimalDual_mem A w₀ lam₀ mu₀ hj
    · rw [stateMu_ofPrimalDual_notMem A w₀ lam₀ mu₀ hj]
      exact (hkkt₀.lam_eq_zero_of_ineqCon_ne_zero
        (by rw [← hA₀, P.mem_activeFinset_iff] at hj; exact hj)).symm
  have hwp_cont : ContinuousAt (fun p ↦ (stateW (sStar p), p)) p₀ :=
    ((stateWCLM' A).continuous.continuousAt.comp hcont).prodMk continuousAt_id
  have hwp_val : (stateW (sStar p₀), p₀) = (w₀, p₀) := by simp [hs₀]
  let H : EuclideanSpace ℝ (Fin n_p) → Matrix (Fin n_w) (Fin n_w) ℝ := fun p ↦
    Optimization.hessianMatrix
      (fun x ↦ P.lagrangian x p (stateLam (sStar p)) (stateMu (sStar p))) (stateW (sStar p))
  have hH_cont : ∀ r s : Fin n_w, ContinuousAt (fun p ↦ H p r s) p₀ := by
    intro r s
    have hcomp_hess : ∀ {φ : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_p) → ℝ},
        ContDiffAt ℝ 2 (Function.uncurry φ) (w₀, p₀) →
        ContinuousAt (fun p ↦ Optimization.hessianMatrix (fun x ↦ φ x p) (stateW (sStar p)) r s)
          p₀ := fun hφ ↦
      (ContinuousAt.comp (f := fun p ↦ (stateW (sStar p), p))
        (by rw [hwp_val]; exact continuousAt_hessianMatrix_partialW hφ r s) hwp_cont).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hevH : (fun p ↦ H p r s) =ᶠ[𝓝 p₀] fun p ↦
        Optimization.hessianMatrix (fun x ↦ P.obj x p) (stateW (sStar p)) r s +
        (∑ i : Fin n_c, stateLam (sStar p) i *
          Optimization.hessianMatrix (fun x ↦ P.eqCon i x p) (stateW (sStar p)) r s) +
        (∑ j : {j : Fin n_g // j ∈ A}, stateMuA (sStar p) j *
          Optimization.hessianMatrix (fun x ↦ P.ineqCon j.1 x p) (stateW (sStar p)) r s) := by
      filter_upwards [hev_base] with p ⟨hC2p, _, _, _⟩
      rw [show H p r s = _ from hessianMatrix_lagrangian_eq_sum P _ _ hC2p r s]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n_g ↦ j ∈ A)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n_g ↦ j ∉ A),
          stateMu (sStar p) j *
            Optimization.hessianMatrix (fun x ↦ P.ineqCon j x p) (stateW (sStar p)) r s = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [stateMu_notMem _ (Finset.mem_filter.1 hj).2, zero_mul]
      rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter (fun j : Fin n_g ↦ j ∈ A))
        (p := fun j : Fin n_g ↦ j ∈ A) (fun _ ↦ Finset.mem_filter_univ _)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [stateMu_mem _ j.2]; rfl
    have h1 : ContinuousAt (fun p ↦ ∑ i : Fin n_c, stateLam (sStar p) i *
        Optimization.hessianMatrix (fun x ↦ P.eqCon i x p) (stateW (sStar p)) r s) p₀ :=
      tendsto_sum_real Finset.univ _ _ fun i _ ↦
        ((((ContinuousLinearMap.proj i).comp (stateLamCLM' A)).continuous.continuousAt.comp
          hcont).mul (hcomp_hess (hC2.2.1 i))).tendsto
    have h2 : ContinuousAt (fun p ↦ ∑ j : {j : Fin n_g // j ∈ A}, stateMuA (sStar p) j *
        Optimization.hessianMatrix (fun x ↦ P.ineqCon j.1 x p) (stateW (sStar p)) r s) p₀ :=
      tendsto_sum_real Finset.univ _ _ fun j _ ↦
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
          (stateMuACLM' A)).continuous.continuousAt.comp hcont).mul
          (hcomp_hess (hC2.2.2 j.1))).tendsto
    exact (((hcomp_hess hC2.1).add h1).add h2).congr hevH.symm
  by_contra hnot
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.eventually_nhds_iff.1 hev_base
  have hex : ∀ n : ℕ, ∃ p : EuclideanSpace ℝ (Fin n_p),
      dist p p₀ < min r₀ (1 / ((n : ℝ) + 1)) ∧
      ¬ P.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p := fun n ↦ by
    by_contra hall; push Not at hall
    exact hnot (Metric.eventually_nhds_iff.2 ⟨min r₀ (1 / ((n : ℝ) + 1)),
      lt_min hr₀_pos (by positivity), hall⟩)
  choose pSeq hpDist hpNot using hex
  have hp_tend : Tendsto pSeq atTop (𝓝 p₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (hpDist n).trans_le ((min_le_right _ _).trans (h1.trans hN.le))
  have hbad : ∀ n : ℕ, ∃ d : EuclideanSpace ℝ (Fin n_w), d ∈ Metric.sphere 0 1 ∧
      (∀ i, fderiv ℝ (fun x ↦ P.eqCon i x (pSeq n)) (stateW (sStar (pSeq n))) d = 0) ∧
      (∀ j ∈ A, fderiv ℝ (fun x ↦ P.ineqCon j x (pSeq n)) (stateW (sStar (pSeq n))) d = 0) ∧
      d.ofLp ⬝ᵥ (H (pSeq n) *ᵥ d.ofLp) ≤ 0 := fun n ↦ by
    have hbase := hr₀_sub ((hpDist n).trans_le (min_le_left _ _))
    have hns := hpNot n
    rw [ParametricNLP.hasSSOSC_iff, Optimization.ParametricNLP.hasSOSC_iff_hessianMatrix] at hns
    push Not at hns; obtain ⟨u, hu_cone, hu_ne, hu_le⟩ := hns
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
    let d := ‖u‖⁻¹ • u
    have hd_norm : ‖d‖ = 1 := by simp [d, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hker :=
      (Optimization.ParametricNLP.mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity
        hbase.2.1 hbase.2.2.1).1 hu_cone
    refine ⟨d, by simpa [Metric.mem_sphere, dist_zero_right] using hd_norm,
      fun i ↦ by simp [d, hker.1 i], fun j hj ↦ ?_, ?_⟩
    · have hjS : j ∈ P.activeSet (stateW (sStar (pSeq n))) (pSeq n) := by
        rw [← P.mem_activeFinset_iff_mem_activeSet, hbase.2.2.2]; exact hj
      simp [d, hker.2 j hjS]
    · have hscale : d.ofLp ⬝ᵥ (H (pSeq n) *ᵥ d.ofLp) =
          (‖u‖⁻¹) ^ 2 * (u.ofLp ⬝ᵥ (H (pSeq n) *ᵥ u.ofLp)) := by
        have hdLp : d.ofLp = ‖u‖⁻¹ • u.ofLp := rfl
        rw [hdLp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu_le
  choose dSeq hdSphere hdEq hdIneq hdQuad using hbad
  obtain ⟨d₀, hd₀_mem, φ, hφ_mono, hd_tend⟩ := (isCompact_sphere 0 1).tendsto_subseq hdSphere
  have hpφ : Tendsto (pSeq ∘ φ) atTop (𝓝 p₀) := hp_tend.comp hφ_mono.tendsto_atTop
  have hwpφ : Tendsto (fun k ↦ (stateW (sStar (pSeq (φ k))), pSeq (φ k))) atTop (𝓝 (w₀, p₀)) := by
    have h := hwp_cont.tendsto.comp hpφ
    rw [hwp_val] at h
    exact h
  have hd_coord : ∀ r : Fin n_w, Tendsto (fun k ↦ (dSeq (φ k)).ofLp r) atTop (𝓝 (d₀.ofLp r)) :=
    fun r ↦ (PiLp.continuous_apply 2 (fun _ : Fin n_w ↦ ℝ) r).continuousAt.tendsto.comp hd_tend
  have hd₀_eq : ∀ i : Fin n_c, fderiv ℝ (fun x ↦ P.eqCon i x p₀) w₀ d₀ = 0 := fun i ↦ by
    rw [fderiv_apply_eq_sum_coordDerivW']
    have ht : Tendsto (fun k ↦ ∑ r : Fin n_w,
        coordDerivW (fun x ↦ P.eqCon i x (pSeq (φ k))) (stateW (sStar (pSeq (φ k)))) r *
          (dSeq (φ k)).ofLp r) atTop
        (𝓝 (∑ r : Fin n_w, coordDerivW (fun x ↦ P.eqCon i x p₀) w₀ r * d₀.ofLp r)) :=
      tendsto_sum_real Finset.univ _ _ fun r _ ↦
        ((continuousAt_coordDerivW_joint (hC2.2.1 i) r).tendsto.comp hwpφ).mul (hd_coord r)
    have h0 : (fun k ↦ ∑ r : Fin n_w,
        coordDerivW (fun x ↦ P.eqCon i x (pSeq (φ k))) (stateW (sStar (pSeq (φ k)))) r *
          (dSeq (φ k)).ofLp r) = fun _ ↦ 0 := funext fun k ↦ by
      rw [← fderiv_apply_eq_sum_coordDerivW']; exact hdEq (φ k) i
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hd₀_ineq : ∀ j ∈ P.activeSet w₀ p₀, fderiv ℝ (fun x ↦ P.ineqCon j x p₀) w₀ d₀ = 0 := by
    intro j hj
    have hjA : j ∈ A := by rw [← hA₀, P.mem_activeFinset_iff_mem_activeSet]; exact hj
    rw [fderiv_apply_eq_sum_coordDerivW']
    have ht : Tendsto (fun k ↦ ∑ r : Fin n_w,
        coordDerivW (fun x ↦ P.ineqCon j x (pSeq (φ k))) (stateW (sStar (pSeq (φ k)))) r *
          (dSeq (φ k)).ofLp r) atTop
        (𝓝 (∑ r : Fin n_w, coordDerivW (fun x ↦ P.ineqCon j x p₀) w₀ r * d₀.ofLp r)) :=
      tendsto_sum_real Finset.univ _ _ fun r _ ↦
        ((continuousAt_coordDerivW_joint (hC2.2.2 j) r).tendsto.comp hwpφ).mul (hd_coord r)
    have h0 : (fun k ↦ ∑ r : Fin n_w,
        coordDerivW (fun x ↦ P.ineqCon j x (pSeq (φ k))) (stateW (sStar (pSeq (φ k)))) r *
          (dSeq (φ k)).ofLp r) = fun _ ↦ 0 := funext fun k ↦ by
      rw [← fderiv_apply_eq_sum_coordDerivW']; exact hdIneq (φ k) j hjA
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hd₀_cone : d₀ ∈ P.criticalCone w₀ p₀ mu₀ :=
    (Optimization.ParametricNLP.mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity
      hkkt₀ hstrict₀).2 ⟨hd₀_eq, hd₀_ineq⟩
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by simp [h0] at hd₀_mem
  have hquad_tend : Tendsto (fun k ↦ (dSeq (φ k)).ofLp ⬝ᵥ (H (pSeq (φ k)) *ᵥ (dSeq (φ k)).ofLp))
      atTop (𝓝 (d₀.ofLp ⬝ᵥ (H p₀ *ᵥ d₀.ofLp))) := by
    simp only [dotProduct, mulVec]
    exact tendsto_sum_real Finset.univ _ _ fun r _ ↦ (hd_coord r).mul <|
      tendsto_sum_real Finset.univ _ _ fun s _ ↦ ((hH_cont r s).tendsto.comp hpφ).mul (hd_coord s)
  have hquad_le := le_of_tendsto hquad_tend (Eventually.of_forall fun k ↦ hdQuad (φ k))
  have hHp0 : H p₀ = Optimization.hessianMatrix (fun x ↦ P.lagrangian x p₀ lam₀ mu₀) w₀ := by
    dsimp only [H]; rw [hmu₀_eq, hs₀, stateW_ofPrimalDual, stateLam_ofPrimalDual]
  rw [hHp0] at hquad_le
  exact not_lt.2 hquad_le
    (((Optimization.ParametricNLP.hasSOSC_iff_hessianMatrix P w₀ p₀ lam₀ mu₀).1 hssosc₀)
      d₀ hd₀_cone hd₀_ne)

end PersistenceHelpers

/-! ### 2. Fiacco (1976) Local KKT Solution Branch -/

section LocalKKTBranch
variable {n_w n_p n_c n_g : ℕ}

/-- **Fiacco (1976) Local KKT Solution Branch**: under joint $C^2$ regularity
(`asm:TwiceDifferentiable`) and KKT + LICQ + SSOSC + strict complementarity (`asm:UniqueMinima`)
at `(w₀, lam₀, mu₀, p₀)`, there exist open neighborhoods `U` of `p₀` and `V` of
`ofPrimalDual A w₀ lam₀ mu₀` and a $C^1$ primal-dual branch `sStar` on `U` passing through
`ofPrimalDual A w₀ lam₀ mu₀` at `p₀` with strict Fréchet derivative `sensitivityMatrix`, local
uniqueness in `V`, constant active set `A`, persistence of KKT optimality, LICQ, strict
complementarity, and SSOSC, strict and isolated local optimality on `U`, and local Lipschitz
stability `‖sStar p - ofPrimalDual A w₀ lam₀ mu₀‖ ≤ L_s * ‖p - p₀‖`. -/
theorem exists_local_kkt_branch (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC2 : P.HasC2Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    ∃ (sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A)
      (L_s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n_p))) (V : Set (ActiveState n_w n_c A)),
      0 < L_s ∧ IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ ofPrimalDual A w₀ lam₀ mu₀ ∈ V ∧
      sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀ ∧
      ContDiffOn ℝ 1 sStar U ∧
      HasStrictFDerivAt sStar
        (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap p₀ ∧
      ∀ p ∈ U,
        compactKKTMap P A (sStar p) p = 0 ∧
        P.IsKKTPoint (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
        P.activeFinset (stateW (sStar p)) p = A ∧
        P.HasLICQ (stateW (sStar p)) p ∧
        P.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
        P.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
        Optimization.IsStrictLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) (stateW (sStar p)) ∧
        Optimization.IsIsolatedLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p)
          (stateW (sStar p)) ∧
        ‖sStar p - ofPrimalDual A w₀ lam₀ mu₀‖ ≤ L_s * ‖p - p₀‖ ∧
        (∀ s ∈ V, compactKKTMap P A s p = 0 ↔ s = sStar p) := by
  intro A
  let s₀ := ofPrimalDual A w₀ lam₀ mu₀
  let F : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A → ActiveState n_w n_c A :=
    fun z ↦ compactKKTMap P A z.2 z.1
  have hmu0_inact : ∀ j ∉ A, mu₀ j = 0 := fun j hj ↦
    hkkt₀.lam_eq_zero_of_ineqCon_ne_zero (by simpa [A, P.mem_activeFinset_iff] using hj)
  have hunit : IsUnit (kktMatrix P A w₀ lam₀ mu₀ p₀) :=
    kktMatrix_isUnit_of_hasLICQ_hasSSOSC P hC2.contDiffAt_obj_x hC2.contDiffAt_eqCon_x
      hC2.contDiffAt_ineqCon_x hmu0_inact hlicq₀ hssosc₀
  obtain ⟨W, hW_open, hW_mem, hW_obj, hW_eq, hW_ineq⟩ :=
    (Optimization.ParametricNLP.hasC2Regularity_iff_exists_isOpen_contDiffOn P w₀ p₀).1 hC2
  let wpMap : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →
      EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) := fun z ↦ (stateW z.2, z.1)
  let S' : Set (EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A) := wpMap ⁻¹' W
  have hS'_open : IsOpen S' :=
    hW_open.preimage (((stateWCLM' A).continuous.comp continuous_snd).prodMk continuous_fst)
  have hS'_mem : (p₀, s₀) ∈ S' := by simpa [S', wpMap, s₀] using hW_mem
  have hF_cdOn : ContDiffOn ℝ 1 F S' := fun z hz ↦ by
    have hzW := hW_open.mem_nhds hz
    have hC2z : P.HasC2Regularity (stateW z.2) z.1 :=
      ⟨hW_obj.contDiffAt hzW, fun i ↦ (hW_eq i).contDiffAt hzW, fun j ↦ (hW_ineq j).contDiffAt hzW⟩
    have hcd := contDiffAt_compactKKTMap P A (stateLam z.2) (stateMu z.2) hC2z
    rw [ofPrimalDual_toPrimalDual] at hcd
    exact hcd.contDiffWithinAt
  have hF_cdAt : ContDiffAt ℝ 1 F (p₀, s₀) := hF_cdOn.contDiffAt (hS'_open.mem_nhds hS'_mem)
  have hF_fd := hasFDerivAt_compactKKTMap P A (lam₀ := lam₀) hC2 hmu0_inact
  let M := kktMatrix P A w₀ lam₀ mu₀ p₀
  let N := paramSensitivityMatrix P A w₀ lam₀ mu₀ p₀
  have hf2_eq : fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _ =
      M.toEuclideanLin.toContinuousLinearMap := by
    rw [hF_fd.fderiv]; exact ContinuousLinearMap.ext fun v ↦ PiLp.ext fun k ↦ by simp [M]
  have hf1_eq : fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inl ℝ _ _ =
      N.toEuclideanLin.toContinuousLinearMap := by
    rw [hF_fd.fderiv]; exact ContinuousLinearMap.ext fun v ↦ PiLp.ext fun k ↦ by simp [N]
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hunit
  let eM : ActiveState n_w n_c A ≃L[ℝ] ActiveState n_w n_c A :=
    { toLinearEquiv :=
        { toFun := M.toEuclideanLin, invFun := M⁻¹.toEuclideanLin
          left_inv := fun v ↦ PiLp.ext fun k ↦ by
            change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) k = v.ofLp k
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec]
          right_inv := fun v ↦ PiLp.ext fun k ↦ by
            change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) k = v.ofLp k
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
          map_add' := map_add _, map_smul' := map_smul _ }
      continuous_toFun := M.toEuclideanLin.toContinuousLinearMap.continuous
      continuous_invFun := M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous }
  have hinv : (fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible :=
    ⟨eM, hf2_eq.symm⟩
  obtain ⟨U₁, hU₁_open, hp₀_U₁, hsStar_cdOn⟩ :=
    hF_cdOn.exists_isOpen_contDiffOn_implicitFunction hS'_open hS'_mem one_ne_zero hinv
  set sStar := hF_cdAt.implicitFunction one_ne_zero hinv
  have hsStar0 : sStar p₀ = s₀ := hF_cdAt.implicitFunction_apply_self one_ne_zero hinv
  have hsStar_cdAt : ContDiffAt ℝ 1 sStar p₀ := hF_cdAt.contDiffAt_implicitFunction one_ne_zero hinv
  have hsStar_sd_raw := hF_cdAt.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
  have hderiv_eq : -(fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _).inverse ∘L
      (fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inl ℝ _ _) =
      (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap := by
    have hinv_eq : (fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _).inverse =
        eM.symm.toContinuousLinearMap := by rw [hf2_eq]; exact ContinuousLinearMap.inverse_equiv eM
    rw [hinv_eq, hf1_eq]
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun k ↦ ?_
    rw [sensitivityMatrix_def]
    change -(M⁻¹ *ᵥ (N *ᵥ v.ofLp)) k = ((-(M⁻¹ * N)) *ᵥ v.ofLp) k
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply]
  have hsStar_sd : HasStrictFDerivAt sStar
      (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap p₀ := by
    rwa [hderiv_eq] at hsStar_sd_raw
  have hF0 : F (p₀, s₀) = 0 := by
    rw [show F (p₀, s₀) = compactKKTMap P A s₀ p₀ from rfl, compactKKTMap_eq_zero_iff]
    have hp₀ := (P.isKKTPoint_iff w₀ lam₀ mu₀ p₀).1 hkkt₀
    have hmu_eq : stateMu s₀ = mu₀ := by
      ext j; by_cases hj : j ∈ A
      · exact stateMu_ofPrimalDual_mem A w₀ lam₀ mu₀ hj
      · rw [stateMu_ofPrimalDual_notMem A w₀ lam₀ mu₀ hj, hmu0_inact j hj]
    exact ⟨by simpa [s₀, hmu_eq, ParametricNLP.lagrangianGrad_def] using hp₀.2.2.2, hp₀.1.1,
      fun j hj ↦ by simpa [s₀, A, P.mem_activeFinset_iff] using hj⟩
  have hiff_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A in 𝓝 (p₀, s₀),
      F z = 0 ↔ sStar z.1 = z.2 := by
    simpa only [hF0] using hF_cdAt.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hiff_ev
  obtain ⟨pp, hpp, ps, hps, hiff_prod⟩ := hiff_ev
  obtain ⟨U_u, hUu_sub, hUu_open, hp₀_Uu⟩ := _root_.eventually_nhds_iff.1 hpp
  obtain ⟨V, hV_sub, hV_open, hs₀_V⟩ := _root_.eventually_nhds_iff.1 hps
  let H := (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap
  let L_s : ℝ := ‖H‖ + 1
  have hLs_pos : 0 < L_s := by positivity
  have hev_lip : ∀ᶠ p in 𝓝 p₀, ‖sStar p - s₀‖ ≤ L_s * ‖p - p₀‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.1 hsStar_sd.hasFDerivAt.isLittleO zero_lt_one]
      with p hp
    rw [hsStar0, one_mul] at hp
    have htri : ‖sStar p - s₀‖ ≤ ‖sStar p - s₀ - H (p - p₀)‖ + ‖H (p - p₀)‖ := by
      calc ‖sStar p - s₀‖ = ‖(sStar p - s₀ - H (p - p₀)) + H (p - p₀)‖ := by abel_nf
        _ ≤ ‖sStar p - s₀ - H (p - p₀)‖ + ‖H (p - p₀)‖ := norm_add_le _ _
    have hH := H.le_opNorm (p - p₀)
    dsimp only [L_s]; nlinarith [norm_nonneg (p - p₀)]
  have hsStar_cont : ContinuousAt sStar p₀ := hsStar_cdAt.continuousAt
  have hwp_cont : ContinuousAt (fun p ↦ (stateW (sStar p), p)) p₀ :=
    ((stateWCLM' A).continuous.continuousAt.comp hsStar_cont).prodMk continuousAt_id
  have hwp_val : (stateW (sStar p₀), p₀) = (w₀, p₀) := by simp [hsStar0, s₀]
  have hev_C2 : ∀ᶠ p in 𝓝 p₀, P.HasC2Regularity (stateW (sStar p)) p := by
    filter_upwards [hwp_cont.eventually (hwp_val.symm ▸ hW_open.mem_nhds hW_mem)] with p hpW
    have hnh := hW_open.mem_nhds hpW
    exact ⟨hW_obj.contDiffAt hnh, fun i ↦ (hW_eq i).contDiffAt hnh,
      fun j ↦ (hW_ineq j).contDiffAt hnh⟩
  have hev_F : ∀ᶠ p in 𝓝 p₀, compactKKTMap P A (sStar p) p = 0 := by
    filter_upwards [hF_cdAt.eventually_apply_implicitFunction one_ne_zero hinv] with p hp
    change F (p, sStar p) = 0; rw [hp, hF0]
  have hev_inact : ∀ᶠ p in 𝓝 p₀, ∀ j ∉ A, P.ineqCon j (stateW (sStar p)) p < 0 := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : j ∈ A
    · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
    · have hlt0 : P.ineqCon j w₀ p₀ < 0 :=
        lt_of_le_of_ne (hkkt₀.ineqCon_nonpos j) (by simpa [A, P.mem_activeFinset_iff] using hj)
      have hcont_j : ContinuousAt (fun p ↦ P.ineqCon j (stateW (sStar p)) p) p₀ :=
        ContinuousAt.comp (g := Function.uncurry (P.ineqCon j)) (f := fun p ↦ (stateW (sStar p), p))
          (by rw [hwp_val]; exact (hC2.2.2 j).continuousAt) hwp_cont
      filter_upwards [hcont_j.eventually (Iio_mem_nhds (by simpa [hsStar0, s₀] using hlt0))]
        with p hp _ using hp
  have hev_mu : ∀ᶠ p in 𝓝 p₀, ∀ j ∈ A, 0 < stateMu (sStar p) j := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : j ∈ A
    · have hpos0 : 0 < mu₀ j := ((P.hasStrictComplementarity_iff w₀ mu₀ p₀).1 hstrict₀) j hj
      have hcont_mu : ContinuousAt (fun p ↦ stateMu (sStar p) j) p₀ := by
        have heq_f : (fun p ↦ stateMu (sStar p) j) = fun p ↦ stateMuA (sStar p) ⟨j, hj⟩ :=
          funext fun p ↦ stateMu_mem (sStar p) hj
        rw [heq_f]
        exact (((ContinuousLinearMap.proj ⟨j, hj⟩).comp
          (stateMuACLM' A)).continuous.continuousAt).comp hsStar_cont
      filter_upwards [hcont_mu.eventually
        (Ioi_mem_nhds
          (by simpa [hsStar0, s₀, stateMu_ofPrimalDual_mem A w₀ lam₀ mu₀ hj] using hpos0))]
        with p hp _ using hp
    · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hj
  have hev_base : ∀ᶠ p in 𝓝 p₀, P.HasC2Regularity (stateW (sStar p)) p ∧
      P.IsKKTPoint (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
      P.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
      P.activeFinset (stateW (sStar p)) p = A := by
    filter_upwards [hev_C2, hev_F, hev_inact, hev_mu] with p hC2p hFp hinact hmu
    obtain ⟨hgrad, heq, hineqA⟩ := (compactKKTMap_eq_zero_iff P A (sStar p) p).1 hFp
    have hact_eq : P.activeFinset (stateW (sStar p)) p = A := by
      ext j; rw [P.mem_activeFinset_iff]
      by_cases hj : j ∈ A; · simp [hj, hineqA j hj]
      · simp [hj, (hinact j hj).ne]
    refine ⟨hC2p, ?_, by rw [P.hasStrictComplementarity_iff, hact_eq]; exact hmu, hact_eq⟩
    rw [P.isKKTPoint_iff]
    refine ⟨⟨heq, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, hgrad⟩
    · by_cases hj : j ∈ A; · exact (hineqA j hj).le
      · exact (hinact j hj).le
    · by_cases hj : j ∈ A; · exact (hmu j hj).le
      · rw [stateMu_notMem (sStar p) hj]
    · by_cases hj : j ∈ A; · rw [hineqA j hj, mul_zero]
      · rw [stateMu_notMem (sStar p) hj, zero_mul]
  have hev_licq := eventually_hasLICQ_along P A hC2 rfl hlicq₀ (by simp [hsStar0, s₀]) hsStar_cont
    (hev_base.mono fun _ h ↦ h.2.2.2)
  have hev_ssosc :=
    eventually_hasSSOSC_along P A hC2 hkkt₀ hstrict₀ hssosc₀ rfl hsStar0 hsStar_cont hev_base
  have hev_all : ∀ᶠ p in 𝓝 p₀,
      compactKKTMap P A (sStar p) p = 0 ∧
      P.IsKKTPoint (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
      P.activeFinset (stateW (sStar p)) p = A ∧
      P.HasLICQ (stateW (sStar p)) p ∧
      P.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
      P.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
      Optimization.IsStrictLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) (stateW (sStar p)) ∧
      Optimization.IsIsolatedLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) (stateW (sStar p)) ∧
      ‖sStar p - s₀‖ ≤ L_s * ‖p - p₀‖ := by
    filter_upwards [hev_F, hev_base, hev_licq, hev_ssosc, hev_lip]
      with p hFp ⟨hC2p, hkktp, hstrictp, hactp⟩ hlicqp hssoscp hlipp
    exact ⟨hFp, hkktp, hactp, hlicqp, hstrictp, hssoscp,
      P.isStrictLocalMinOn_of_hasSSOSC hC2p hkktp hstrictp hssoscp,
      P.isIsolatedLocalMinOn_of_hasSSOSC hC2p hkktp hlicqp hstrictp hssoscp, hlipp⟩
  obtain ⟨U_prop, hUprop_sub, hUprop_open, hp₀_Uprop⟩ := _root_.eventually_nhds_iff.1 hev_all
  let U := (U₁ ∩ U_u) ∩ U_prop
  refine ⟨sStar, L_s, U, V, hLs_pos, (hU₁_open.inter hUu_open).inter hUprop_open,
    ⟨⟨hp₀_U₁, hp₀_Uu⟩, hp₀_Uprop⟩, hV_open, hs₀_V, hsStar0,
    hsStar_cdOn.mono fun p hp ↦ hp.1.1, hsStar_sd, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hUprop_sub p hp.2
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun s hs ↦ ?_⟩
  have hiff := hiff_prod (hUu_sub p hp.1.2) (hV_sub s hs)
  exact ⟨fun h0 ↦ (hiff.1 h0).symm, fun heq ↦ hiff.2 heq.symm⟩

end LocalKKTBranch

/-! ### 3. Theorem 1: Linear Predictor Taylor Expansion and Error Bounds -/

section TheoremDataAugment
variable {n_w n_p n_c n_g n_u n_theta : ℕ}

/-- First-order Taylor remainder bound: for every `ε > 0`, eventually as `Δp → 0`,
`‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤ ε * ‖Δp‖`. -/
theorem linearPredictor_eventually_norm_sub_le (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ}
    {mu₀ : Fin n_g → ℝ} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A}
    (hs₀ : sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀)
    (hDeriv : HasFDerivAt sStar
      (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap p₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δp in 𝓝 (0 : EuclideanSpace ℝ (Fin n_p)),
      ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤ ε * ‖Δp‖ := by
  have ht : Tendsto (fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ p₀ + Δp) (𝓝 0) (𝓝 p₀) := by
    simpa only [add_zero] using (tendsto_const_nhds.add tendsto_id :
      Tendsto (fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ p₀ + Δp) (𝓝 0) (𝓝 (p₀ + 0)))
  filter_upwards [ht.eventually (Asymptotics.isLittleO_iff.1 hDeriv.isLittleO hε)] with Δp hΔp
  rw [hs₀, add_sub_cancel_left] at hΔp
  rw [linearPredictor_def, ← sub_sub]
  exact hΔp

/-- **Theorem 1 (`\label{thm:DataAugment}`, `\eqref{Eq:Taylor}`)**: first-order Taylor asymptotic
`‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ / ‖Δp‖ → 0` as `Δp → 0` (`Δp ≠ 0`). -/
theorem linearPredictor_first_order_taylor (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ}
    {mu₀ : Fin n_g → ℝ} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A}
    (hs₀ : sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀)
    (hDeriv : HasFDerivAt sStar
      (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap p₀) :
    Tendsto
      (fun Δp : EuclideanSpace ℝ (Fin n_p) ↦
        ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ / ‖Δp‖)
      (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [linearPredictor_eventually_norm_sub_le P A hs₀ hDeriv (half_pos hε)]
    with Δp hΔp hne
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hpos : 0 < ‖Δp‖ := norm_pos_iff.2 hne
  exact (div_lt_iff₀ hpos).2 (hΔp.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hpos))

/-- **Quadratic Taylor error bound (`\eqref{Eq:Taylor}`)**: when `fderiv ℝ sStar` is
`L_d`-Lipschitz on a convex set `S` containing `p₀` and `p₀ + Δp`,
`‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤ (L_d / 2) * ‖Δp‖ ^ 2`. -/
theorem linearPredictor_quadratic_error_of_lipschitzDerivative
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ Δp : EuclideanSpace ℝ (Fin n_p)}
    {sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A}
    {S : Set (EuclideanSpace ℝ (Fin n_p))} {L_d : NNReal}
    (hconv : Convex ℝ S) (hp₀ : p₀ ∈ S) (hp : p₀ + Δp ∈ S)
    (hs₀ : sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀)
    (hdiff : ∀ p ∈ S, DifferentiableAt ℝ sStar p)
    (hfderiv₀ : fderiv ℝ sStar p₀ =
      (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap)
    (hlip : LipschitzOnWith L_d (fderiv ℝ sStar) S) :
    ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤
      ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2 := by
  have hq := NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
    hconv (fun p hpS ↦ (hdiff p hpS).hasFDerivAt) hlip hp₀ hp
  rw [hs₀, hfderiv₀, add_sub_cancel_left] at hq
  rw [linearPredictor_def, ← sub_sub]
  exact hq

/-- **Theorem 1 control action error bound**: the predicted control
action error is bounded by the full reduced primal-dual state predictor error. -/
theorem linearPredictor_action_error_le (π : ParametricPolicy n_w n_p n_u n_theta)
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w₀ : EuclideanSpace ℝ (Fin n_w)) (lam₀ : Fin n_c → ℝ) (mu₀ : Fin n_g → ℝ)
    (p₀ Δp : EuclideanSpace ℝ (Fin n_p)) (s : ActiveState n_w n_c A) :
    ‖π.extractActiveAction (linearPredictor P A w₀ lam₀ mu₀ p₀ Δp) - π.extractActiveAction s‖ ≤
      ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - s‖ :=
  π.norm_extractActiveAction_sub_le (linearPredictor P A w₀ lam₀ mu₀ p₀ Δp) s

end TheoremDataAugment

end Papers.arxiv_2303_05607
