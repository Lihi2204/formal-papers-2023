module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_10287.TruncatedNormal

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean and Covariance Identities for Truncated Multivariate Normal Distributions

Differentiation under the integral sign for the normalizing constant
$C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$, together with Lemma `\label{lem_mean_covariance}`
and strict positive definiteness
of the covariance matrix $\boldsymbol{\Lambda} = \mathrm{Cov}(\mathbf{X})$ (`arXiv:2303.10287v3`,
Section 4 and Section 7.3).

## Main declarations

- `Papers.arxiv_2303_10287.hasFDerivAt_truncNormNormConst`,
  `Papers.arxiv_2303_10287.gradNormConst_apply`,
  `Papers.arxiv_2303_10287.hasDerivAt_truncNormNormConst_line`,
  `Papers.arxiv_2303_10287.hasFDerivAt_gradNormConst`,
  `Papers.arxiv_2303_10287.hessNormConst_apply`:
  first and second derivatives of $C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with respect to
  $\boldsymbol{\mu}$.
- `Papers.arxiv_2303_10287.truncNormMGF_eq`, `Papers.arxiv_2303_10287.truncNormMGF_pos`,
  `Papers.arxiv_2303_10287.truncNormCGF_eq`:
  moment- and cumulant-generating functions.
- `Papers.arxiv_2303_10287.truncNormMean_eq`, `Papers.arxiv_2303_10287.truncNormCov_eq`,
  `Papers.arxiv_2303_10287.truncNormCov_posDef`:
  Lemma `\label{lem_mean_covariance}` and strict
  positive definiteness of $\boldsymbol{\Lambda}$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  Section 4 and Section 7.3):
  - `\label{eq_cgf}`: `truncNormCGF_eq`.
  - `\label{eq_nu_ML}`: `truncNormMean_eq`.
  - `\label{eq_Lambda_ML}`: `truncNormCov_eq`.
  - `\label{lem_mean_covariance}`: `truncNormCGF_eq`, `truncNormMean_eq`, `truncNormCov_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_10287

/-! ### Local Linear Algebra and Measurability Helpers -/

private lemma inner_toEuclideanLin_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_sum, inner_toEuclideanLin_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hA.apply i j]; ring

private lemma quadForm_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Finsupp (Fin d) ℝ) :
    (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) =
      ⟪WithLp.toLp 2 (v : Fin d → ℝ),
        A.toEuclideanLin (WithLp.toLp 2 (v : Fin d → ℝ))⟫ := by
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp), inner_toEuclideanLin_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial]; ring

private lemma abs_coord_le_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

private lemma continuous_gaussKernel {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫)) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).inner
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))))

private lemma continuous_coord_PsiMat_sub {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (PsiMat.toEuclideanLin (w - μ)) i) :=
  (PiLp.continuous_apply 2 _ i).comp
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))

private lemma integrable_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Derivatives of the Normalizing Constant Under the Integral Sign -/

private lemma hasFDerivAt_gaussKernel_mu {d : ℕ} {PsiMat : Matrix (Fin d) (Fin d) ℝ}
    (hPsi_symm : PsiMat.IsSymm) (m w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ Real.exp (-(1 / 2 : ℝ) * ⟪w - x, PsiMat.toEuclideanLin (w - x)⟫))
      ((Real.exp (-(1 / 2 : ℝ) * ⟪w - m, PsiMat.toEuclideanLin (w - m)⟫)) •
        innerSL ℝ (PsiMat.toEuclideanLin (w - m))) m := by
  let LPsi := LinearMap.toContinuousLinearMap PsiMat.toEuclideanLin
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ w - x)
      (-ContinuousLinearMap.id ℝ _) m := by simpa using (hasFDerivAt_id m).const_sub w
  have hLPsi : HasFDerivAt (fun x ↦ PsiMat.toEuclideanLin (w - x)) (-LPsi) m :=
    ((LPsi.hasFDerivAt.comp m hsub).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [LPsi])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt m
    ((hsub.inner ℝ hLPsi).const_mul (-(1 / 2 : ℝ)))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, inner_neg_left, inner_neg_right]
  dsimp only [LPsi, LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm (A := PsiMat) hPsi_symm (w - m) v,
    real_inner_comm v ((Matrix.toEuclideanLin PsiMat) (w - m))]; ring

private lemma abs_coord_PsiMat_sub_le {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    {μ₀ μ : EuclideanSpace ℝ (Fin d)} (hμ : ‖μ - μ₀‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(PsiMat.toEuclideanLin (w - μ)) i| ≤
      (∑ j : Fin d, |PsiMat i j|) * (‖w‖ + (‖μ₀‖ + 1)) := by
  have hc : (PsiMat.toEuclideanLin (w - μ)) i = ∑ j : Fin d, PsiMat i j * (w j - μ j) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hμ_norm : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
    simpa [sub_add_cancel] using (norm_add_le (μ - μ₀) μ₀).trans (by linarith)
  rw [hc, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |w j - μ j| ≤ |w j| + |μ j| := abs_sub _ _
      _ ≤ ‖w‖ + ‖μ‖ := add_le_add (abs_coord_le_norm w j) (abs_coord_le_norm μ j)
      _ ≤ ‖w‖ + (‖μ₀‖ + 1) := by linarith)

private lemma norm_sub_le_add_of_ball {d : ℕ} {μ m : EuclideanSpace ℝ (Fin d)}
    (hm : ‖m - μ‖ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    ‖w - m‖ ≤ ‖w‖ + (‖μ‖ + 1) := by
  have hm_norm : ‖m‖ ≤ ‖μ‖ + 1 := by
    simpa [sub_add_cancel] using (norm_add_le (m - μ) μ).trans (by linarith)
  exact (norm_sub_le w m).trans (by linarith)

private lemma integrable_and_hasFDerivAt_truncNormNormConst {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ (Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
        innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)))
      (orthantLebesgue d) ∧
    HasFDerivAt (fun m ↦ truncNormNormConst d m S)
      (∫ w, (Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
        innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ))
        ∂(orthantLebesgue d)) μ := by
  let PsiMat := (S : Matrix (Fin d) (Fin d) ℝ)⁻¹
  let LPsi := LinearMap.toContinuousLinearMap PsiMat.toEuclideanLin
  obtain ⟨δ, c₀, M₀, hδ, hc₀, _, hdom⟩ := exists_local_gauss_dominator μ hS.inv
  let B : ℝ := M₀ * ‖LPsi‖
  rw [show (fun m ↦ truncNormNormConst d m S) =
      fun m ↦ ∫ w, Real.exp (-(1 / 2 : ℝ) * ⟪w - m, PsiMat.toEuclideanLin (w - m)⟫)
        ∂(orthantLebesgue d) from funext fun m ↦ truncNormNormConst_def d m S]
  refine integrable_and_hasFDerivAt_orthant_integral_poly_exp
    (a₂ := 0) (a₁ := B) (a₀ := B * (‖μ‖ + 1)) (lt_min hδ zero_lt_one) hc₀
    (fun m ↦ continuous_gaussKernel PsiMat m)
    ((continuous_gaussKernel PsiMat μ).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp
        (LPsi.continuous.comp (continuous_id.sub continuous_const))))
    ((integrable_poly_mul_gaussKernel μ hS.inv (f := fun _ ↦ 1) continuous_const
      (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _))
    (fun w m _ ↦ hasFDerivAt_gaussKernel_mu hS.inv.1 m w)
    (fun m hm w ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hm
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), innerSL_apply_norm]
      exact (mul_le_mul (hdom m PsiMat (lt_of_lt_of_le hm (min_le_left _ _))
          (fun _ _ ↦ by simpa [PsiMat] using hδ) w)
        ((LPsi.le_opNorm (w - m)).trans (mul_le_mul_of_nonneg_left
          (norm_sub_le_add_of_ball (lt_of_lt_of_le hm (min_le_right _ _)).le w) (norm_nonneg LPsi)))
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [B]; ring))

/-- Fréchet differentiability of $C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with respect to
$\boldsymbol{\mu}$. -/
theorem hasFDerivAt_truncNormNormConst {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (μ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun m ↦ truncNormNormConst d m S)
      (∫ w, (Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
        innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ))
        ∂(orthantLebesgue d)) μ :=
  (integrable_and_hasFDerivAt_truncNormNormConst hS μ).2

@[simp]
theorem gradNormConst_apply {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradNormConst d μ S i =
      ∫ w, ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) i *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)
        ∂(orthantLebesgue d) := by
  obtain ⟨hint, hf⟩ := integrable_and_hasFDerivAt_truncNormNormConst hS μ
  rw [gradNormConst_def, WithLp.ofLp_toLp, hf.fderiv,
    ContinuousLinearMap.integral_apply hint (EuclideanSpace.single i 1)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul, mul_comm])

/-- Directional derivative of $\boldsymbol{\mu} \mapsto C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$
along $\mathbf{v}$. -/
theorem hasDerivAt_truncNormNormConst_line {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (μ v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ truncNormNormConst d (μ + s • v) S)
      ⟪v, gradNormConst d μ S⟫ 0 := by
  obtain ⟨hint, hf⟩ := integrable_and_hasFDerivAt_truncNormNormConst hS μ
  refine (HasFDerivAt.comp_hasDerivAt_of_eq 0 hf
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add μ) (by simp)).congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply hint v, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, gradNormConst_apply hS]
  rw [show (fun w ↦ ((Real.exp (-(1 / 2 : ℝ) *
        ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
      innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ))) v) =
      fun w ↦ ∑ i : Fin d, ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) i *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫) * v i from
      funext fun _ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finset_sum_mem Finset.univ fun i _ ↦ ?_]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_mul_const]
  · let PsiMat := (S : Matrix (Fin d) (Fin d) ℝ)⁻¹
    exact (integrable_poly_mul_gaussKernel μ hS.inv (continuous_coord_PsiMat_sub PsiMat μ i)
      (a₂ := 0) (a₁ := ∑ j, |PsiMat i j|) (a₀ := (∑ j, |PsiMat i j|) * (‖μ‖ + 1)) fun w ↦ by
        linarith [abs_coord_PsiMat_sub_le PsiMat (by simp : ‖μ - μ‖ ≤ 1) w i]).mul_const _

private lemma hasFDerivAt_coord_mul_gaussKernel {d : ℕ} {PsiMat : Matrix (Fin d) (Fin d) ℝ}
    (hPsi_symm : PsiMat.IsSymm) (j : Fin d) (m w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ (PsiMat.toEuclideanLin (w - x)) j *
        Real.exp (-(1 / 2 : ℝ) * ⟪w - x, PsiMat.toEuclideanLin (w - x)⟫))
      ((Real.exp (-(1 / 2 : ℝ) * ⟪w - m, PsiMat.toEuclideanLin (w - m)⟫)) •
        ((PsiMat.toEuclideanLin (w - m)) j • innerSL ℝ (PsiMat.toEuclideanLin (w - m)) -
          (EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap PsiMat.toEuclideanLin)))
      m := by
  let LPsi := LinearMap.toContinuousLinearMap PsiMat.toEuclideanLin
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ w - x)
      (-ContinuousLinearMap.id ℝ _) m := by simpa using (hasFDerivAt_id m).const_sub w
  have hcoord : HasFDerivAt (fun x ↦ (PsiMat.toEuclideanLin (w - x)) j)
      (-((EuclideanSpace.proj j).comp LPsi)) m :=
    (((EuclideanSpace.proj j).comp LPsi).hasFDerivAt.comp m hsub).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [LPsi])
  refine (hcoord.mul (hasFDerivAt_gaussKernel_mu hPsi_symm m w)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    FunLike.coe_smul, Pi.smul_apply, sub_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
  ring

private lemma integrable_and_hasFDerivAt_gradNormConst_coord {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Integrable (fun w ↦ (Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
        (((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) j •
            innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) -
          (EuclideanSpace.proj j).comp
            (LinearMap.toContinuousLinearMap (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin)))
      (orthantLebesgue d) ∧
    HasFDerivAt (fun m ↦ gradNormConst d m S j)
      (∫ w, (Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
        (((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) j •
            innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) -
          (EuclideanSpace.proj j).comp
            (LinearMap.toContinuousLinearMap (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin))
        ∂(orthantLebesgue d)) μ := by
  let PsiMat := (S : Matrix (Fin d) (Fin d) ℝ)⁻¹
  let LPsi := LinearMap.toContinuousLinearMap PsiMat.toEuclideanLin
  obtain ⟨δ, c₀, M₀, hδ, hc₀, hM₀, hdom⟩ := exists_local_gauss_dominator μ hS.inv
  let A₂ : ℝ := ∑ b : Fin d, |PsiMat j b|
  let R : ℝ := ‖μ‖ + 1
  let B : ℝ := M₀ * (A₂ * ‖LPsi‖)
  rw [show (fun m ↦ gradNormConst d m S j) =
      fun m ↦ ∫ w, (PsiMat.toEuclideanLin (w - m)) j *
        Real.exp (-(1 / 2 : ℝ) * ⟪w - m, PsiMat.toEuclideanLin (w - m)⟫)
        ∂(orthantLebesgue d) from funext fun m ↦ gradNormConst_apply hS m j]
  refine integrable_and_hasFDerivAt_orthant_integral_poly_exp
    (a₂ := B) (a₁ := 2 * B * R)
    (a₀ := B * R ^ 2 + M₀ * ‖(EuclideanSpace.proj j).comp LPsi‖) (lt_min hδ zero_lt_one) hc₀
    (fun m ↦ (continuous_coord_PsiMat_sub PsiMat m j).mul (continuous_gaussKernel PsiMat m))
    ((continuous_gaussKernel PsiMat μ).smul
      (((continuous_coord_PsiMat_sub PsiMat μ j).smul
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp
          (LPsi.continuous.comp (continuous_id.sub continuous_const)))).sub continuous_const))
    (integrable_poly_mul_gaussKernel μ hS.inv (continuous_coord_PsiMat_sub PsiMat μ j)
      (a₂ := 0) (a₁ := A₂) (a₀ := A₂ * R) fun w ↦ by
        linarith [abs_coord_PsiMat_sub_le PsiMat (by simp : ‖μ - μ‖ ≤ 1) w j])
    (fun w m _ ↦ hasFDerivAt_coord_mul_gaussKernel hS.inv.1 j m w)
    (fun m hm w ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hm
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hmul : |(PsiMat.toEuclideanLin (w - m)) j| * ‖PsiMat.toEuclideanLin (w - m)‖ ≤
          (A₂ * ‖LPsi‖) * (‖w‖ + R) ^ 2 :=
        (mul_le_mul (abs_coord_PsiMat_sub_le PsiMat (lt_of_lt_of_le hm (min_le_right _ _)).le w j)
          ((LPsi.le_opNorm (w - m)).trans (mul_le_mul_of_nonneg_left
            (norm_sub_le_add_of_ball (lt_of_lt_of_le hm (min_le_right _ _)).le w)
            (norm_nonneg LPsi)))
          (norm_nonneg _)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by dsimp only [R]; positivity)))
          |>.trans_eq (by ring)
      have htri := norm_sub_le ((PsiMat.toEuclideanLin (w - m)) j •
        innerSL ℝ (PsiMat.toEuclideanLin (w - m))) ((EuclideanSpace.proj j).comp LPsi)
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm] at htri
      have hfactor : ‖((PsiMat.toEuclideanLin (w - m)) j •
          innerSL ℝ (PsiMat.toEuclideanLin (w - m)) - (EuclideanSpace.proj j).comp LPsi)‖ ≤
          A₂ * ‖LPsi‖ * ‖w‖ ^ 2 + 2 * (A₂ * ‖LPsi‖) * R * ‖w‖ +
            (A₂ * ‖LPsi‖ * R ^ 2 + ‖(EuclideanSpace.proj j).comp LPsi‖) := by nlinarith
      exact (mul_le_mul (hdom m PsiMat (lt_of_lt_of_le hm (min_le_left _ _))
          (fun _ _ ↦ by simpa [PsiMat] using hδ) w)
        hfactor (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [B]; ring))

/-- Fréchet differentiability of $(\nabla C)(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with
respect to $\boldsymbol{\mu}$. -/
theorem hasFDerivAt_gradNormConst {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (μ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun m ↦ gradNormConst d m S)
      (∑ j : Fin d,
        (∫ w, (Real.exp (-(1 / 2 : ℝ) *
            ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) •
          (((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) j •
              innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) -
            (EuclideanSpace.proj j).comp
              (LinearMap.toContinuousLinearMap (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin))
          ∂(orthantLebesgue d)).smulRight (EuclideanSpace.single j 1)) μ := by
  rw [show (fun m ↦ gradNormConst d m S) =
      fun m ↦ ∑ j : Fin d, gradNormConst d m S j • EuclideanSpace.single j 1 by
        ext m i; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]]
  exact HasFDerivAt.fun_sum fun j _ ↦
    (integrable_and_hasFDerivAt_gradNormConst_coord hS μ j).2.smul_const _

@[simp]
theorem hessNormConst_apply {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessNormConst d μ S i j =
      ∫ w, (((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) i *
          ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) j -
          (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ i j) *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)
        ∂(orthantLebesgue d) := by
  obtain ⟨hint, _⟩ := integrable_and_hasFDerivAt_gradNormConst_coord hS μ j
  rw [hessNormConst_def, Matrix.of_apply, (hasFDerivAt_gradNormConst hS μ).fderiv,
    FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j _ fun hj ↦ False.elim (hj (Finset.mem_univ j))]
  · simp only [PiLp.single_apply, ↓reduceIte, mul_one]
    rw [ContinuousLinearMap.integral_apply hint (EuclideanSpace.single i 1)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      have hej : ((EuclideanSpace.proj j).comp
          (LinearMap.toContinuousLinearMap (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin))
          (EuclideanSpace.single i 1) = (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ i j := by
        rw [← hS.inv.1.apply i j]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, sub_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, hej, smul_eq_mul]; ring)
  · intro _ _ hkj; simp [Ne.symm hkj]

private lemma hasDerivAt_gradNormConst_line {d : ℕ} {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (μ v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    HasDerivAt (fun s : ℝ ↦ gradNormConst d (μ + s • v) S k)
      (∑ l : Fin d, v l * hessNormConst d μ S l k) 0 := by
  refine (HasFDerivAt.comp_hasDerivAt_of_eq 0
    (integrable_and_hasFDerivAt_gradNormConst_coord hS μ k).2
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add μ) (by simp)).congr_deriv ?_
  let L := ∫ w, Real.exp (-(1 / 2 : ℝ) *
      ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫) •
    (((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) k •
      innerSL ℝ ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)) -
      (EuclideanSpace.proj k).comp
        (LinearMap.toContinuousLinearMap (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin))
    ∂(orthantLebesgue d)
  change L v = _
  have hLv : L v = ∑ l : Fin d, v l * L (EuclideanSpace.single l 1) := by
    have hsum : v = ∑ l : Fin d, v l • EuclideanSpace.single l 1 := by
      ext; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
    conv_lhs => rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hLv]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1
  rw [hessNormConst_def, Matrix.of_apply, (hasFDerivAt_gradNormConst hS μ).fderiv,
    FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single k _ fun hk ↦ False.elim (hk (Finset.mem_univ k))]
  · simp only [ContinuousLinearMap.smulRight_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]; rfl
  · intro _ _ hmk; simp [Ne.symm hmk]

/-! ### Mean and Covariance Identities -/

private lemma toEuclideanLin_inv_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v := by
  ext; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]

private lemma toEuclideanLin_mul_inv_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := by
  ext; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]

private lemma complete_square_mgf {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x μ t : EuclideanSpace ℝ (Fin d)) :
    ⟪t, x⟫ - (1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
      ⟪t, μ⟫ + (1 / 2 : ℝ) * ⟪t, S.toEuclideanLin t⟫ -
        (1 / 2 : ℝ) * ⟪x - (μ + S.toEuclideanLin t),
          S⁻¹.toEuclideanLin (x - (μ + S.toEuclideanLin t))⟫ := by
  have hStSinv : ∀ y, ⟪S.toEuclideanLin t, S⁻¹.toEuclideanLin y⟫ = ⟪t, y⟫ := fun y ↦ by
    rw [real_inner_comm, inner_toEuclideanLin_symm (A := S) hS.1 (S⁻¹.toEuclideanLin y) t,
      toEuclideanLin_mul_inv_self hS]
  rw [show x - (μ + S.toEuclideanLin t) = (x - μ) - S.toEuclideanLin t by abel]
  simp only [map_sub, toEuclideanLin_inv_mul_self hS, inner_sub_left, inner_sub_right, hStSinv,
    real_inner_comm x t, real_inner_comm μ t, real_inner_comm (S.toEuclideanLin t) t]; ring

private lemma tilted_pdf_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t x : EuclideanSpace ℝ (Fin d)) :
    Real.exp ⟪t, x⟫ * truncNormPDF d μ S x =
      ((truncNormNormConst d μ S)⁻¹ *
        Real.exp (⟪t, μ⟫ + (1 / 2 : ℝ) *
          ⟪t, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t⟫) *
        truncNormNormConst d (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) S) *
      truncNormPDF d (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) S x := by
  by_cases hx : x ∈ posOrthant d
  · simp only [truncNormPDF_of_mem _ _ hx]
    have hC2 :=
      (truncNormNormConst_pos (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) hS).ne'
    have hsq := complete_square_mgf hS x μ t
    rw [← mul_assoc (Real.exp ⟪t, x⟫), mul_comm (Real.exp ⟪t, x⟫), mul_assoc, ← Real.exp_add,
      show ⟪t, x⟫ + -(1 / 2 : ℝ) *
          ⟪x - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x - μ)⟫ =
        (⟪t, μ⟫ + (1 / 2 : ℝ) * ⟪t, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t⟫) +
        -(1 / 2 : ℝ) * ⟪x - (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t),
          (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin
            (x - (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t))⟫ by linarith,
      Real.exp_add]; field_simp [hC2]
  · simp [truncNormPDF_of_notMem _ _ hx]

/-- Moment-generating function identity (`truncated_multivariate_normal_TEST_v6.tex:959`). -/
theorem truncNormMGF_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t : EuclideanSpace ℝ (Fin d)) :
    truncNormMGF d μ S t =
      (truncNormNormConst d μ S)⁻¹ *
        Real.exp (⟪t, μ⟫ + (1 / 2 : ℝ) *
          ⟪t, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t⟫) *
        truncNormNormConst d (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) S := by
  rw [truncNormMGF_def, funext (tilted_pdf_eq μ hS t), integral_const_mul,
    integral_truncNormPDF _ hS, mul_one]

theorem truncNormMGF_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t : EuclideanSpace ℝ (Fin d)) :
    0 < truncNormMGF d μ S t := by
  rw [truncNormMGF_eq μ hS t]
  exact mul_pos (mul_pos (inv_pos.mpr (truncNormNormConst_pos μ hS)) (Real.exp_pos _))
    (truncNormNormConst_pos _ hS)

/-- Cumulant-generating function formula (`\label{eq_cgf}` in `\label{lem_mean_covariance}`). -/
theorem truncNormCGF_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t : EuclideanSpace ℝ (Fin d)) :
    truncNormCGF d μ S t =
      -Real.log (truncNormNormConst d μ S) + ⟪t, μ⟫ +
        (1 / 2 : ℝ) * ⟪t, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t⟫ +
        Real.log (truncNormNormConst d
          (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) S) := by
  rw [truncNormCGF_def, truncNormMGF_eq μ hS t]
  have hC1 := (truncNormNormConst_pos μ hS).ne'
  have hC2 := (truncNormNormConst_pos (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t) hS).ne'
  rw [Real.log_mul (mul_ne_zero (inv_ne_zero hC1) (Real.exp_pos _).ne') hC2,
    Real.log_mul (inv_ne_zero hC1) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

private lemma measurable_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Measurable (truncNormPDF d μ S) := by
  rw [truncNormPDF_def]
  exact (continuous_const.mul (continuous_gaussKernel _ μ)).measurable.indicator
    (measurableSet_posOrthant d)

private lemma integrable_poly_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : Continuous p) {a₂ a₁ a₀ : ℝ}
    (hb : ∀ x, |p x| ≤ a₂ * ‖x‖ ^ 2 + a₁ * ‖x‖ + a₀) :
    Integrable (fun x ↦ p x * truncNormPDF d μ S x) volume := by
  rw [show (fun x ↦ p x * truncNormPDF d μ S x) =
      (posOrthant d).indicator (fun w ↦ p w * ((truncNormNormConst d μ S)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫))) from funext fun x ↦ by
      by_cases hx : x ∈ posOrthant d <;> simp [hx],
    integrable_indicator_iff (measurableSet_posOrthant d)]
  change Integrable _ (volume.restrict (posOrthant d)); rw [← orthantLebesgue_def]
  exact ((integrable_poly_mul_gaussKernel μ hS.inv hp hb).const_mul
    (truncNormNormConst d μ S)⁻¹).congr (ae_of_all _ fun w ↦ by dsimp only; ring)

private lemma sub_coord_prod_bound {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(x i - c i) * (x j - c j)| ≤ 1 * ‖x‖ ^ 2 + (|c i| + |c j|) * ‖x‖ + |c i| * |c j| := by
  have ha : |x i - c i| ≤ ‖x‖ + |c i| := by
    linarith [abs_sub (x i) (c i), abs_coord_le_norm x i]
  have hb : |x j - c j| ≤ ‖x‖ + |c j| := by
    linarith [abs_sub (x j) (c j), abs_coord_le_norm x j]
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Integrability of $(w_i - c_i)(w_j - c_j)$ against a Gaussian kernel on $\mathbb{R}_+^d$. -/
theorem integrable_sub_coord_mul_gaussKernel {d : ℕ} (μ c : EuclideanSpace ℝ (Fin d))
    {Psi : Matrix (Fin d) (Fin d) ℝ} (hPsi : Psi.PosDef) (i j : Fin d) :
    Integrable (fun w ↦ (w i - c i) * (w j - c j) *
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, Psi.toEuclideanLin (w - μ)⟫)) (orthantLebesgue d) :=
  integrable_poly_mul_gaussKernel μ hPsi
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).mul
      ((PiLp.continuous_apply 2 _ j).sub continuous_const))
    (sub_coord_prod_bound c i j)

private lemma integrable_sub_coord_mul_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (c : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun x ↦ (x i - c i) * (x j - c j) * truncNormPDF d μ S x) volume :=
  integrable_poly_truncNormPDF μ hS
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).mul
      ((PiLp.continuous_apply 2 _ j).sub continuous_const))
    (sub_coord_prod_bound c i j)

/-- Second uncentered/shifted cross-moment identity:
$\mathbb{E}[(X_i - c_i)(X_j - c_j)] = \Lambda_{i,j} + (\nu_i - c_i)(\nu_j - c_j)$. -/
theorem integral_sub_coord_mul_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (c : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (∫ x, (x i - c i) * (x j - c j) * truncNormPDF d μ S x) =
      truncNormCov d μ S i j +
        (truncNormMean d μ S i - c i) * (truncNormMean d μ S j - c j) := by
  let ν := truncNormMean d μ S
  have hzero : ∀ r : Fin d, ∫ x, (x r - ν r) * truncNormPDF d μ S x = 0 := fun r ↦ by
    rw [show (fun x ↦ (x r - ν r) * truncNormPDF d μ S x) =
        fun x ↦ x r * truncNormPDF d μ S x - ν r * truncNormPDF d μ S x from funext fun _ ↦ by ring,
      integral_sub
        (integrable_poly_truncNormPDF μ hS (PiLp.continuous_apply 2 _ r)
          (a₂ := 0) (a₁ := 1) (a₀ := 0) fun x ↦ by simpa using abs_coord_le_norm x r)
        (integrable_poly_truncNormPDF μ hS (p := fun _ ↦ ν r) continuous_const
          (a₂ := 0) (a₁ := 0) (a₀ := |ν r|) fun _ ↦ by norm_num),
      integral_const_mul, ← truncNormMean_apply, integral_truncNormPDF μ hS]; dsimp only [ν]; ring
  have hint_lin := fun k r ↦ (integrable_poly_truncNormPDF μ hS (p := fun x ↦ x r - ν r)
    ((PiLp.continuous_apply 2 _ r).sub continuous_const)
    (a₂ := 0) (a₁ := 1) (a₀ := |ν r|) fun x ↦ by
      linarith [abs_sub (x r) (ν r), abs_coord_le_norm x r]).const_mul k
  have hint_cov := integrable_sub_coord_mul_truncNormPDF μ hS ν i j
  have hint_k := integrable_poly_truncNormPDF μ hS
    (p := fun _ ↦ (ν i - c i) * (ν j - c j)) continuous_const
    (a₂ := 0) (a₁ := 0) (a₀ := |(ν i - c i) * (ν j - c j)|) fun _ ↦ by norm_num
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (x i - ν i) * (x j - ν j) * truncNormPDF d μ S x
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (ν i - c i) * ((x j - ν j) * truncNormPDF d μ S x)
  let f3 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (ν j - c j) * ((x i - ν i) * truncNormPDF d μ S x)
  let f4 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (ν i - c i) * (ν j - c j) * truncNormPDF d μ S x
  have heq : (fun x ↦ (x i - c i) * (x j - c j) * truncNormPDF d μ S x) =
      fun x ↦ (f1 x + f2 x) + (f3 x + f4 x) := funext fun x ↦ by
    dsimp only [f1, f2, f3, f4]; ring
  have h12 : Integrable (fun x ↦ f1 x + f2 x) volume := hint_cov.add (hint_lin (ν i - c i) j)
  have h34 : Integrable (fun x ↦ f3 x + f4 x) volume := (hint_lin (ν j - c j) i).add hint_k
  rw [heq, integral_add h12 h34, integral_add hint_cov (hint_lin (ν i - c i) j),
    integral_add (hint_lin (ν j - c j) i) hint_k]
  change (∫ x, (x i - truncNormMean d μ S i) * (x j - truncNormMean d μ S j) *
      truncNormPDF d μ S x) +
    (∫ x, (ν i - c i) * ((x j - ν j) * truncNormPDF d μ S x)) +
    ((∫ x, (ν j - c j) * ((x i - ν i) * truncNormPDF d μ S x)) +
      ∫ x, (ν i - c i) * (ν j - c j) * truncNormPDF d μ S x) = _
  rw [← truncNormCov_apply d μ S i j, integral_const_mul, integral_const_mul, integral_const_mul,
    hzero j, hzero i, integral_truncNormPDF μ hS]
  dsimp only [ν]; ring

private lemma mgf_shifted_gauss_bound {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t v : EuclideanSpace ℝ (Fin d)) :
    ∃ (ε c₀ C₀ : ℝ), 0 < ε ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ s : ℝ, |s| < ε → ∀ x : EuclideanSpace ℝ (Fin d),
        Real.exp ⟪t + s • v, x⟫ * truncNormPDF d μ S x ≤ C₀ * Real.exp (-c₀ * ‖x‖ ^ 2) := by
  let SMat := (S : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨δ, c₀, M₀, hδ, hc₀, hM₀, hdom⟩ :=
    exists_local_gauss_dominator (μ + SMat.toEuclideanLin t) hS.inv
  let L : ℝ := ‖SMat.toEuclideanLin v‖ + 1
  let K₀ : ℝ := (truncNormNormConst d μ S)⁻¹ *
    Real.exp (|⟪t, μ⟫| + |⟪v, μ⟫| + (1 / 2 : ℝ) * (|⟪t, SMat.toEuclideanLin t⟫| +
      2 * |⟪t, SMat.toEuclideanLin v⟫| + |⟪v, SMat.toEuclideanLin v⟫|))
  have hK₀ : 0 < K₀ := mul_pos (inv_pos.mpr (truncNormNormConst_pos μ hS)) (Real.exp_pos _)
  refine ⟨min 1 δ / L, c₀, K₀ * M₀, div_pos (lt_min zero_lt_one hδ) (by dsimp only [L]; positivity),
    hc₀, mul_pos hK₀ hM₀, fun s hs x ↦ ?_⟩
  have hs1 : |s| ≤ 1 := ((hs.trans_le (div_le_self (lt_min zero_lt_one hδ).le
    (by dsimp only [L]; linarith [norm_nonneg (SMat.toEuclideanLin v)]))).trans_le
    (min_le_left _ _)).le
  by_cases hx : x ∈ posOrthant d
  · have hs_μ : ‖(μ + SMat.toEuclideanLin (t + s • v)) - (μ + SMat.toEuclideanLin t)‖ < δ := by
      rw [show (μ + SMat.toEuclideanLin (t + s • v)) - (μ + SMat.toEuclideanLin t) =
          s • SMat.toEuclideanLin v by rw [map_add, map_smul]; abel, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖SMat.toEuclideanLin v‖ ≤ (min 1 δ / L) * ‖SMat.toEuclideanLin v‖ :=
            mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
        _ < min 1 δ := by dsimp only [L]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                          nlinarith [norm_nonneg (SMat.toEuclideanLin v), lt_min zero_lt_one hδ]
        _ ≤ δ := min_le_right _ _
    have h1 : ⟪t + s • v, μ⟫ ≤ |⟪t, μ⟫| + |⟪v, μ⟫| := by
      rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
      have := mul_le_mul_of_nonneg_right hs1 (abs_nonneg ⟪v, μ⟫)
      linarith [le_abs_self ⟪t, μ⟫, le_abs_self (s * ⟪v, μ⟫), abs_mul s ⟪v, μ⟫]
    have h2 : ⟪t + s • v, SMat.toEuclideanLin (t + s • v)⟫ ≤
        |⟪t, SMat.toEuclideanLin t⟫| + 2 * |⟪t, SMat.toEuclideanLin v⟫| +
          |⟪v, SMat.toEuclideanLin v⟫| := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right,
        inner_toEuclideanLin_symm (A := SMat) hS.1 v t]; simp only [conj_trivial]
      have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      have ha2 := le_abs_self (2 * s * ⟪t, SMat.toEuclideanLin v⟫)
      have ha3 := le_abs_self (s ^ 2 * ⟪v, SMat.toEuclideanLin v⟫)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul, abs_pow, sq_abs] at ha3
      linarith [le_abs_self ⟪t, SMat.toEuclideanLin t⟫,
        mul_le_mul_of_nonneg_right hs1 (abs_nonneg ⟪t, SMat.toEuclideanLin v⟫),
        mul_le_mul_of_nonneg_right hs2 (abs_nonneg ⟪v, SMat.toEuclideanLin v⟫)]
    have hC2 := (truncNormNormConst_pos (μ + SMat.toEuclideanLin (t + s • v)) hS).ne'
    rw [tilted_pdf_eq μ hS (t + s • v) x, truncNormPDF_of_mem _ _ hx,
      show ∀ a b : ℝ, (a * truncNormNormConst d (μ + SMat.toEuclideanLin (t + s • v)) S) *
        ((truncNormNormConst d (μ + SMat.toEuclideanLin (t + s • v)) S)⁻¹ * b) = a * b from
        fun _ _ ↦ by field_simp [hC2]]
    have hexp_le : Real.exp (⟪t + s • v, μ⟫ +
          (1 / 2 : ℝ) * ⟪t + s • v, SMat.toEuclideanLin (t + s • v)⟫) ≤
        Real.exp (|⟪t, μ⟫| + |⟪v, μ⟫| + (1 / 2 : ℝ) * (|⟪t, SMat.toEuclideanLin t⟫| +
          2 * |⟪t, SMat.toEuclideanLin v⟫| + |⟪v, SMat.toEuclideanLin v⟫|)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le
        (inv_nonneg.mpr (truncNormNormConst_pos μ hS).le))
      (hdom _ (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ hs_μ (fun _ _ ↦ by simpa using hδ) x)
      (Real.exp_nonneg _) (mul_nonneg (inv_nonneg.mpr (truncNormNormConst_pos μ hS).le)
        (Real.exp_nonneg _))).trans_eq (by dsimp only [K₀]; simp only [neg_mul]; ring)
  · rw [truncNormPDF_of_notMem μ S hx, mul_zero]; exact mul_nonneg (mul_nonneg hK₀.le hM₀.le)
      (Real.exp_nonneg _)

private lemma hasDerivAt_integral_poly_mgf {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (t v : EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_cont : Continuous p)
    {a₁ a₀ : ℝ} (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) (hp_bound : ∀ x, |p x| ≤ a₁ * ‖x‖ + a₀) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, p x * Real.exp ⟪t + s • v, x⟫ * truncNormPDF d μ S x)
      (∫ x, ⟪v, x⟫ * (p x * Real.exp ⟪t, x⟫ * truncNormPDF d μ S x)) 0 := by
  obtain ⟨ε, c₀, C₀, hε, hc₀, _, hdom⟩ := mgf_shifted_gauss_bound μ hS t v
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    p x * Real.exp ⟪t + s • v, x⟫ * truncNormPDF d μ S x
  have hmeas : ∀ s, AEStronglyMeasurable (F s) volume := fun s ↦
    ((hp_cont.mul (Real.continuous_exp.comp
      (continuous_const.inner continuous_id))).aestronglyMeasurable).mul
      (measurable_truncNormPDF μ S).aestronglyMeasurable
  have hbd : ∀ s, |s| < ε → ∀ x, |F s x| ≤ (C₀ * a₁ * ‖x‖ ^ 1 + C₀ * a₀ * ‖x‖ ^ 0) *
      Real.exp (-c₀ * ‖x‖ ^ 2) := fun s hs x ↦ by
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (truncNormPDF_nonneg μ hS x), mul_assoc |p x|]
    exact (mul_le_mul (hp_bound x) (hdom s hs x)
      (mul_nonneg (Real.exp_nonneg _) (truncNormPDF_nonneg μ hS x))
      (add_nonneg (mul_nonneg ha₁ (norm_nonneg x)) ha₀)).trans_eq
      (by simp only [pow_zero, pow_one, mul_one]; ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hε)
      (Eventually.of_forall hmeas)
      (Integrable.mono'
        (((integrable_norm_pow_mul_exp_neg_mul_norm_sq (k := 1) hc₀).const_mul (C₀ * a₁)).add
          ((integrable_norm_pow_mul_exp_neg_mul_norm_sq (k := 0) hc₀).const_mul (C₀ * a₀)))
        (hmeas 0) (ae_of_all _ fun x ↦
          (hbd 0 (by simpa using hε) x).trans_eq (by simp only [Pi.add_apply]; ring)))
      (((continuous_const.inner continuous_id).aestronglyMeasurable).mul (hmeas 0))
      (ae_of_all _ fun x s hs ↦ by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
        change |⟪v, x⟫ * (p x * Real.exp ⟪t + s • v, x⟫ * truncNormPDF d μ S x)| ≤ _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (truncNormPDF_nonneg μ hS x), mul_assoc |p x|]
        exact (mul_le_mul (abs_real_inner_le_norm v x)
          (mul_le_mul (hp_bound x) (hdom s hs x)
            (mul_nonneg (Real.exp_nonneg _) (truncNormPDF_nonneg μ hS x))
            (add_nonneg (mul_nonneg ha₁ (norm_nonneg x)) ha₀))
          (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _)
            (truncNormPDF_nonneg μ hS x)))
          (mul_nonneg (norm_nonneg v) (norm_nonneg x))).trans_eq
          (by simp only [Pi.add_apply, pow_two, pow_one]; ring))
      (((integrable_norm_pow_mul_exp_neg_mul_norm_sq (k := 2) hc₀).const_mul (‖v‖ * C₀ * a₁)).add
        ((integrable_norm_pow_mul_exp_neg_mul_norm_sq (k := 1) hc₀).const_mul (‖v‖ * C₀ * a₀)))
      (ae_of_all _ fun x s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ ⟪t + u • v, x⟫) ⟪v, x⟫ s := by
          simpa using (((hasDerivAt_id s).mul_const ⟪v, x⟫).const_add ⟪t, x⟫).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by rw [inner_add_left, inner_smul_left]; simp)
        convert ((hlin.exp.const_mul (p x)).mul_const (truncNormPDF d μ S x)) using 1
        ring)).2.congr_deriv ?_
  simp only [zero_smul, add_zero]

/-- Mean formula (`\label{eq_nu_ML}` in Lemma `\label{lem_mean_covariance}`). -/
theorem truncNormMean_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    truncNormMean d μ S =
      μ + (truncNormNormConst d μ S)⁻¹ •
        ((S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ S)) := by
  ext i; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ truncNormCGF d μ S (s • e_i))
      (truncNormMean d μ S i) 0 := by
    refine (((Real.hasDerivAt_log
      (by simpa [truncNormMGF_def] using (truncNormMGF_pos μ hS 0).ne')).comp 0
        (hasDerivAt_integral_poly_mgf μ hS 0 e_i (p := fun _ ↦ 1) continuous_const
          le_rfl zero_le_one fun _ ↦ by norm_num)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [truncNormCGF_def, truncNormMGF_def])).congr_deriv ?_
    simp only [zero_smul, add_zero, inner_zero_left, Real.exp_zero, one_mul, mul_one,
      integral_truncNormPDF μ hS, inv_one, truncNormMean_apply]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [e_i, EuclideanSpace.inner_single_left])
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ truncNormCGF d μ S (s • e_i))
      (μ i + (truncNormNormConst d μ S)⁻¹ *
        ((S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ S)) i) 0 := by
    simp_rw [truncNormCGF_eq μ hS]
    have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪s • e_i, μ⟫) (μ i) 0 := by
      simpa [e_i, inner_smul_left, EuclideanSpace.inner_single_left] using
        (hasDerivAt_id (0 : ℝ)).mul_const (μ i)
    have hd3 : HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ⟪s • e_i, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (s • e_i)⟫) 0 0 := by
      rw [show (fun s : ℝ ↦
          (1 / 2 : ℝ) * ⟪s • e_i, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (s • e_i)⟫) =
          fun s : ℝ ↦ (s * s) * ((1 / 2 : ℝ) *
            ⟪e_i, (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e_i⟫) from funext fun _ ↦ by
        rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring]
      exact (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const _).congr_deriv
        (by simp)
    have hd_C : HasDerivAt (fun s : ℝ ↦
        truncNormNormConst d (μ + (S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (s • e_i)) S)
        ⟪(S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e_i, gradNormConst d μ S⟫ 0 := by
      convert hasDerivAt_truncNormNormConst_line hS μ
        ((S : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e_i) using 1; ext s; rw [map_smul]
    refine (((hasDerivAt_const 0 _).add hd2).add hd3).add
      ((Real.hasDerivAt_log (by simpa using (truncNormNormConst_pos μ hS).ne')).comp 0
        hd_C) |>.congr_deriv ?_
    simp only [zero_smul, LinearMap.map_zero, add_zero, zero_add]
    rw [real_inner_comm, inner_toEuclideanLin_symm
      (A := (S : Matrix (Fin d) (Fin d) ℝ)) hS.1 (gradNormConst d μ S) e_i]
    dsimp only [e_i]; rw [EuclideanSpace.inner_single_left]; simp [mul_comm]
  exact hd_lhs.unique hd_rhs

/-- Covariance formula (`\label{eq_Lambda_ML}` in Lemma `\label{lem_mean_covariance}`). -/
theorem truncNormCov_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    truncNormCov d μ S =
      (S : Matrix (Fin d) (Fin d) ℝ) +
        (truncNormNormConst d μ S)⁻¹ •
          ((S : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ S *
            (S : Matrix (Fin d) (Fin d) ℝ)) -
        outerProd (truncNormMean d μ S - μ) (truncNormMean d μ S - μ) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    outerProd_apply, smul_eq_mul]
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let SMat : Matrix (Fin d) (Fin d) ℝ := (S : Matrix (Fin d) (Fin d) ℝ)
  have hmgf0 : truncNormMGF d μ S 0 = 1 := by
    rw [truncNormMGF_def]; simpa using integral_truncNormPDF μ hS
  have hd_lhs : HasDerivAt (fun s : ℝ ↦
      (truncNormMGF d μ S (s • e_i))⁻¹ *
        ∫ x, x j * Real.exp ⟪s • e_i, x⟫ * truncNormPDF d μ S x)
      (truncNormCov d μ S i j) 0 := by
    have hd_den : HasDerivAt (fun s : ℝ ↦ truncNormMGF d μ S (s • e_i))
        (truncNormMean d μ S i) 0 := by
      refine ((hasDerivAt_integral_poly_mgf μ hS 0 e_i (p := fun _ ↦ 1) continuous_const
        le_rfl zero_le_one fun _ ↦ by norm_num).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [truncNormMGF_def])).congr_deriv ?_
      rw [truncNormMean_apply]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [e_i, EuclideanSpace.inner_single_left])
    refine (((hd_den.inv (by simp [hmgf0])).mul
      (hasDerivAt_integral_poly_mgf μ hS 0 e_i (p := fun x ↦ x j) (PiLp.continuous_apply 2 _ j)
        zero_le_one le_rfl fun x ↦ by simpa using abs_coord_le_norm x j)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp only [Pi.inv_apply, zero_smul, add_zero, inner_zero_left, Real.exp_zero, mul_one,
      hmgf0, inv_one, one_pow, div_one, one_mul]
    rw [show (∫ x, ⟪e_i, x⟫ * (x j * truncNormPDF d μ S x)) =
          ∫ x, (x i - (0 : EuclideanSpace ℝ (Fin d)) i) *
            (x j - (0 : EuclideanSpace ℝ (Fin d)) j) * truncNormPDF d μ S x from
          integral_congr_ae (ae_of_all _ fun _ ↦ by
            dsimp only [e_i]; rw [EuclideanSpace.inner_single_left]; simp [mul_assoc]),
      integral_sub_coord_mul_truncNormPDF μ hS 0 i j, truncNormCov_apply, ← truncNormMean_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]; ring
  have hd_rhs : HasDerivAt (fun s : ℝ ↦
      truncNormMean d (μ + SMat.toEuclideanLin (s • e_i)) S j)
      (SMat i j + (truncNormNormConst d μ S)⁻¹ *
        (SMat * hessNormConst d μ S * SMat) i j -
        (truncNormMean d μ S - μ) i * (truncNormMean d μ S - μ) j) 0 := by
    have hSei_apply : ∀ m : Fin d, (SMat.toEuclideanLin e_i) m = SMat i m := fun m ↦ by
      dsimp only [e_i]; simp only [SMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa using (hS.1.apply m i).symm
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (μ + SMat.toEuclideanLin (s • e_i)) j) (SMat i j) 0 := by
      simpa [PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul, hSei_apply] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (SMat i j)).const_add (μ j)
    have hd_C : HasDerivAt (fun s : ℝ ↦
        truncNormNormConst d (μ + SMat.toEuclideanLin (s • e_i)) S)
        ⟪SMat.toEuclideanLin e_i, gradNormConst d μ S⟫ 0 := by
      convert hasDerivAt_truncNormNormConst_line hS μ (SMat.toEuclideanLin e_i) using 1
      ext s; rw [map_smul]
    have hd_sum : HasDerivAt (fun s : ℝ ↦
        ∑ k : Fin d, SMat j k * gradNormConst d (μ + SMat.toEuclideanLin (s • e_i)) S k)
        (∑ k : Fin d, SMat j k *
          ∑ l : Fin d, (SMat.toEuclideanLin e_i) l * hessNormConst d μ S l k) 0 := by
      convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
        (hasDerivAt_gradNormConst_line hS μ (SMat.toEuclideanLin e_i) k).const_mul
          (SMat j k) using 1; ext s; simp [map_smul]
    refine (hd_lin.add ((hd_C.inv
      (by simpa using (truncNormNormConst_pos μ hS).ne')).mul hd_sum)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        rw [truncNormMean_eq _ hS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp [SMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct])
      |>.congr_deriv ?_
    simp only [Pi.inv_apply, zero_smul, LinearMap.map_zero, add_zero]
    have hC_inner : ⟪SMat.toEuclideanLin e_i, gradNormConst d μ S⟫ =
        (SMat.toEuclideanLin (gradNormConst d μ S)) i := by
      rw [real_inner_comm, inner_toEuclideanLin_symm (A := SMat) hS.1 (gradNormConst d μ S) e_i]
      dsimp only [e_i]; rw [EuclideanSpace.inner_single_left]; simp
    have hsum_j : (∑ k : Fin d, SMat j k * gradNormConst d μ S k) =
        (SMat.toEuclideanLin (gradNormConst d μ S)) j := by
      simp [SMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hhess_prod : (∑ k : Fin d, SMat j k *
          ∑ l : Fin d, (SMat.toEuclideanLin e_i) l * hessNormConst d μ S l k) =
        (SMat * hessNormConst d μ S * SMat) i j := by
      simp only [hSei_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← (show SMat.IsSymm from hS.1).apply j k]; ring
    have hmean_diff : ∀ r : Fin d,
        (truncNormNormConst d μ S)⁻¹ * (SMat.toEuclideanLin (gradNormConst d μ S)) r =
          (truncNormMean d μ S - μ) r := fun r ↦ by
      rw [PiLp.sub_apply, truncNormMean_eq μ hS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [SMat]; ring
    rw [hC_inner, hsum_j, hhess_prod, ← hmean_diff i, ← hmean_diff j]
    field_simp [(truncNormNormConst_pos μ hS).ne']; ring
  refine hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
  dsimp only
  rw [show (fun x ↦ x j * Real.exp ⟪s • e_i, x⟫ * truncNormPDF d μ S x) =
      fun x ↦ truncNormMGF d μ S (s • e_i) *
        (x j * truncNormPDF d (μ + SMat.toEuclideanLin (s • e_i)) S x) from funext fun x ↦ by
      rw [show x j * Real.exp ⟪s • e_i, x⟫ * truncNormPDF d μ S x =
            x j * (Real.exp ⟪s • e_i, x⟫ * truncNormPDF d μ S x) from by ring,
        tilted_pdf_eq μ hS (s • e_i) x, truncNormMGF_eq μ hS (s • e_i)]; dsimp only [SMat]; ring,
    integral_const_mul, inv_mul_cancel_left₀ (truncNormMGF_pos μ hS _).ne', truncNormMean_apply]

/-- Strict positive definiteness of $\boldsymbol{\Lambda} = \mathrm{Cov}(\mathbf{X})$ for
$\boldsymbol{\Sigma} > 0$. -/
theorem truncNormCov_posDef {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    (truncNormCov d μ S).PosDef := by
  refine ⟨truncNormCov_isSymm d μ S, fun v hv ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hu : u ≠ 0 := by simpa [u] using hv
  let ν := truncNormMean d μ S
  have hint_ij := integrable_sub_coord_mul_truncNormPDF μ hS ν
  have hint_term : ∀ i j, Integrable (fun x ↦
      v i * ((x i - ν i) * (x j - ν j) * truncNormPDF d μ S x * v j)) volume := fun i j ↦
    ((hint_ij i j).mul_const (v j)).const_mul (v i)
  have hsum_expand : ∀ x, ⟪u, x - ν⟫ ^ 2 * truncNormPDF d μ S x =
      ∑ i : Fin d, ∑ j : Fin d, v i * ((x i - ν i) * (x j - ν j) * truncNormPDF d μ S x * v j) :=
    fun x ↦ by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_sq : Integrable (fun x ↦ ⟪u, x - ν⟫ ^ 2 * truncNormPDF d μ S x) volume := by
    rw [funext hsum_expand]
    exact integrable_finset_sum_mem Finset.univ fun i _ ↦
      integrable_finset_sum_mem Finset.univ fun j _ ↦ hint_term i j
  have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * truncNormCov d μ S i j * xj) =
      ∫ x, ⟪u, x - ν⟫ ^ 2 * truncNormPDF d μ S x := by
    rw [quadForm_toEuclideanLin, inner_toEuclideanLin_sum, funext hsum_expand,
      integral_finset_sum_mem Finset.univ fun i _ ↦
        integrable_finset_sum_mem Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_mem Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const, truncNormCov_apply]
    ring
  rw [hquad]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪u, x - ν⟫ ^ 2 * truncNormPDF d μ S x
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (sq_nonneg _) (truncNormPDF_nonneg μ hS x)
  by_contra hle; push Not at hle
  have hae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hint_sq).mp
      (le_antisymm hle (integral_nonneg hg_nonneg))
  let U : Set (EuclideanSpace ℝ (Fin d)) := posOrthant d ∩ {x | ⟪u, x - ν⟫ ≠ 0}
  have hU_ne : U.Nonempty := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (by ext i; exact hall i)
    obtain ⟨x₀, hx₀⟩ := nonempty_posOrthant d
    by_cases h0' : ⟪u, x₀ - ν⟫ ≠ 0
    · exact ⟨x₀, hx₀, h0'⟩
    · push Not at h0'
      refine ⟨x₀ + EuclideanSpace.single i₀ 1, mem_posOrthant_iff.mpr fun k ↦ ?_, ?_⟩
      · rw [PiLp.add_apply, PiLp.single_apply]
        by_cases hk : k = i₀
        · subst hk; simp; linarith [mem_posOrthant_iff.mp hx₀ k]
        · simp [hk, mem_posOrthant_iff.mp hx₀ k]
      · dsimp only [mem_ofPred_eq]
        rw [show x₀ + EuclideanSpace.single i₀ 1 - ν =
              (x₀ - ν) + EuclideanSpace.single i₀ 1 by abel,
          inner_add_right, h0', zero_add, EuclideanSpace.inner_single_right,
          conj_trivial, one_mul]
        exact hi₀
  obtain ⟨x, hxU, hxg⟩ : ∃ x ∈ U, g x = 0 := by
    by_contra hall; push Not at hall
    exact ((isOpen_posOrthant d).inter (isOpen_ne.preimage
      (continuous_const.inner (continuous_id.sub continuous_const)))).measure_ne_zero
      volume hU_ne (measure_mono_null (fun x hx ↦ hall x hx) hae)
  have hpos : 0 < g x := mul_pos (sq_pos_of_ne_zero hxU.2)
    (by rw [truncNormPDF_of_mem μ S hxU.1]
        exact mul_pos (inv_pos.mpr (truncNormNormConst_pos μ hS)) (Real.exp_pos _))
  linarith

end Papers.arxiv_2303_10287
