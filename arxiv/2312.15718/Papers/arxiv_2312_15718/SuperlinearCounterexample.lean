module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.SuperlinearConvergence

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples to Unqualified `\eqref{first-regterm}` and Theorem 5.2 for `G_k^1` and `G_k^2`

Formalizes concrete `n = 1, m = 2, p = 1` counterexamples refuting the unqualified Section 5
claims `\eqref{first-regterm}` (`main.tex:961-962`) and Theorem `\ref{slconverge}`
(Theorem 5.2, `main.tex:966-968`) for both composite Hessian approximations `G_k^1` (`hessApprox1`)
and `G_k^2` (`hessApprox2`) when `∇²f(x^k) = Aᵀ ∇²h(Ax^k - b) A ≻ 0` while
`∇²h(Ax^k - b) ⋡ 0`.

## Main declarations

- `Papers.arxiv_2312_15718.hessApprox2_regterm_and_slconverge_counterexample`: explicit `PGiPN`
  sequence using `G_k = hessApprox2` satisfying all standing assumptions, `HessianLipAssm f x`,
  and `IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` for all `q ∈ (1 / (1 + σ), 1]`, for
  which `hessErrorTerm` stays constant `!![1]` (both `minEig` and `‖·‖` equal `1`) while
  `infDist → 0`, and `x` converges only Q-linearly (`1 / 4 ≤ ‖x_{k+1} - x*‖ / ‖x_k - x*‖ < 1 / 2`),
  failing `Optimization.ConvergesQSuperlinearlyTo x xStar` and every rate `q * (1 + σ) > 1`.
- `Papers.arxiv_2312_15718.hessApprox1_regterm_and_slconverge_counterexample`: analogous `PGiPN`
  sequence using `G_k = hessApprox1`, where `hessErrorTerm` stays constant `!![5]` (both `minEig`
  and `‖·‖` equal `5`) and `5 / 8 ≤ ‖x_{k+1} - x*‖ / ‖x_k - x*‖ < 7 / 10`.

## Source correspondence

Refutes literal `\eqref{first-regterm}` (`main.tex:962`) and literal Theorem `\ref{slconverge}`
(`main.tex:966-968`) for `G_k^1, G_k^2` under Assumptions 5.1 and 5.4 alone; compare the sharp
repaired positive theorems `hessApprox{1,2}_error_eq_O_dist` and `slconverge_hessApprox{1,2}` in
`Papers/arxiv_2312_15718/SuperlinearConvergence.lean`.

## Formalization Notes

See `README.md#formalization-notes` for full details on `main.tex:960-968`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

section CounterexampleHelpers

private noncomputable def ce_h : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 2 : ℝ) * (y 1) ^ 2

private def ce_A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![1]]

private noncomputable def ce_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]

private noncomputable def ce_f : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun z ↦ ce_h (matMulLin ce_A z - ce_b)

private def ce_B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]

private noncomputable def ce_l : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-2 : ℝ)]

private noncomputable def ce_u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]

private noncomputable def ce_xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]

private def ce_D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]

private theorem toLp_fin1_apply (a : ℝ) :
    (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) 0 = a := rfl

private theorem ce_h_contDiff : ContDiff ℝ 2 ce_h := by
  have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 1) ^ 2) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact h0.sub h1

private theorem ce_f_eq (z : EuclideanSpace ℝ (Fin 1)) :
    ce_f z = (3 / 2 : ℝ) * (z 0 - 1) ^ 2 := by
  have hc0 : (matMulLin ce_A z - ce_b) 0 = 2 * z 0 - 2 := by
    rw [PiLp.sub_apply, matMulLin_apply_coord]
    simp [ce_A, ce_b]
  have hc1 : (matMulLin ce_A z - ce_b) 1 = z 0 - 1 := by
    rw [PiLp.sub_apply, matMulLin_apply_coord]
    simp [ce_A, ce_b]
  dsimp only [ce_f, ce_h]
  rw [hc0, hc1]; ring

private theorem ce_f_contDiff : ContDiff ℝ 2 ce_f :=
  ce_h_contDiff.comp ((matMulLin ce_A).contDiff.sub contDiff_const)

private theorem ce_grad_f (z : EuclideanSpace ℝ (Fin 1)) :
    gradMap ce_f z = WithLp.toLp 2 ![3 * (z 0 - 1)] := by
  have hfeq : ce_f = fun w : EuclideanSpace ℝ (Fin 1) ↦ (3 / 2 : ℝ) * (w 0 - 1) ^ 2 :=
    funext ce_f_eq
  apply ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradMap, hfeq]
  have hp := (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := z)).sub_const 1).pow 2).const_mul
    (3 / 2 : ℝ))
  have hp' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (3 / 2 : ℝ) * (w 0 - 1) ^ 2)
      ((3 * (z 0 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) z := by
    refine hp.congr_fderiv ?_; ext w; simp [smul_eq_mul]; ring
  rw [hp'.fderiv]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring

private theorem ce_hess_h (y : EuclideanSpace ℝ (Fin 2)) : hessMat ce_h y = ce_D := by
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradMap ce_h z = WithLp.toLp 2 ![z 0, -z 1] := fun z ↦ by
    apply ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradMap]
    have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0) ^ 2)
        (z 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ)
      refine hp.congr_fderiv ?_; ext w; simp; ring
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 1) ^ 2)
        (z 1 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ)
      refine hp.congr_fderiv ?_; ext w; simp; ring
    change fderiv ℝ ((fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0) ^ 2) -
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 1) ^ 2)) z v = _
    rw [(hd0.sub hd1).fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  have hgrad_eq : gradMap ce_h = fun z ↦ (Matrix.toEuclideanLin ce_D : _ →ₗ[ℝ] _) z := by
    ext z i; rw [hgrad z]; fin_cases i <;> simp [ce_D, Matrix.mulVec_diagonal]
  apply Matrix.toEuclideanLin.injective
  have hclm_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.toEuclideanLin ce_D : _ →ₗ[ℝ] _) z) =
      ⇑(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ce_D) :=
    funext fun z ↦ (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) ce_D z).symm
  rw [toEuclideanLin_hessMat, hgrad_eq, hclm_eq,
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ce_D).hasFDerivAt.fderiv]
  exact LinearMap.ext fun z ↦ Matrix.toEuclideanCLM_apply (𝕜 := ℝ) ce_D z

private theorem ce_hess_f (z : EuclideanSpace ℝ (Fin 1)) :
    hessMat ce_f z = Matrix.of ![![(3 : ℝ)]] := by
  change hessMat (fun w ↦ ce_h (matMulLin ce_A w - ce_b)) z = _
  rw [hessMat_comp_affine ce_A ce_b ce_h_contDiff z, ce_hess_h]
  ext i j; fin_cases i; fin_cases j
  simp [ce_A, ce_D, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]; norm_num

private theorem ce_hess_f_posSemidef (z : EuclideanSpace ℝ (Fin 1)) :
    (hessMat ce_f z).PosSemidef := by
  rw [ce_hess_f z, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl),
    fun x ↦ ?_⟩
  have hmv : x 0 * (Matrix.of ![![(3 : ℝ)]] *ᵥ x) 0 = 3 * (x 0) ^ 2 := by
    simp [Matrix.mulVec, dotProduct]; ring
  rw [star_trivial, dotProduct, Fin.sum_univ_one, hmv]; positivity

private theorem ce_minEig_D : minEig ce_D = -1 := by
  have hD_symm : ce_D.IsSymm := Matrix.isSymm_diagonal _
  have hH := Matrix.isHermitian_iff_isSymm.mpr hD_symm
  rw [minEig_of_isSymm hD_symm]
  refine le_antisymm ?_ ?_
  · let x₁ : Fin 2 → ℝ := ![0, 1]
    have hle := hH.minEigenvalue_mul_dotProduct_le x₁
    have hx₁ : x₁ ⬝ᵥ x₁ = 1 := by simp [x₁, dotProduct, Fin.sum_univ_two]
    have hxD : x₁ ⬝ᵥ ce_D *ᵥ x₁ = -1 := by
      simp [x₁, ce_D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    rwa [hx₁, mul_one, hxD] at hle
  · obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi₀]
    let v : EuclideanSpace ℝ (Fin 2) := hH.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
    have hv_eig : ce_D *ᵥ v.ofLp = hH.eigenvalues i₀ • v.ofLp := by
      simpa using hH.mulVec_eigenvectorBasis i₀
    have hdot_v : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq] using hsq.symm
    have hdot_D : v.ofLp ⬝ᵥ ce_D *ᵥ v.ofLp = hH.eigenvalues i₀ := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hdot_v, mul_one]
    have hlow : -1 ≤ v.ofLp ⬝ᵥ ce_D *ᵥ v.ofLp := by
      have h1 : v.ofLp ⬝ᵥ ce_D *ᵥ v.ofLp = (v 0) ^ 2 - (v 1) ^ 2 := by
        simp [ce_D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
      have h2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, pow_two] using hdot_v
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    linarith

private theorem ce_posPartMat_D : posPartMat ce_D = Matrix.diagonal ![(1 : ℝ), 0] := by
  have hD_symm : ce_D.IsSymm := Matrix.isSymm_diagonal _
  have hH := Matrix.isHermitian_iff_isSymm.mpr hD_symm
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hDe0 : Matrix.toEuclideanLin ce_D e₀ = (1 : ℝ) • e₀ := by
    ext i; fin_cases i <;> simp [e₀, ce_D, Matrix.mulVec_diagonal, EuclideanSpace.single]
  have hDe1 : Matrix.toEuclideanLin ce_D e₁ = (-1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [e₁, ce_D, Matrix.mulVec_diagonal, EuclideanSpace.single]
  have hc0 : Matrix.toEuclideanLin (posPartMat ce_D) e₀ = e₀ := by
    have h := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun t : ℝ ↦ max t 0) (μ := (1 : ℝ)) hDe0
    rw [posPartMat_def]; simpa using h
  have hc1 : Matrix.toEuclideanLin (posPartMat ce_D) e₁ = 0 := by
    have h := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun t : ℝ ↦ max t 0) (μ := (-1 : ℝ)) hDe1
    have hmax : max (-1 : ℝ) 0 = 0 := by norm_num
    rw [posPartMat_def]; simpa [hmax] using h
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  have hv_dec : v = v 0 • e₀ + v 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hm0 : Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 0]) e₀ = e₀ := by
    ext i; fin_cases i <;> simp [e₀, Matrix.mulVec_diagonal, EuclideanSpace.single]
  have hm1 : Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 0]) e₁ = 0 := by
    ext i; fin_cases i <;> simp [e₁, Matrix.mulVec_diagonal, EuclideanSpace.single]
  conv_lhs => rw [hv_dec, map_add, map_smul, map_smul, hc0, hc1]
  conv_rhs => rw [hv_dec, map_add, map_smul, map_smul, hm0, hm1]

private theorem ce_minEig_and_norm_scalar_fin1 {c : ℝ} (hc : 0 ≤ c) :
    minEig (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c ∧
      ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = c := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hM_symm : M.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hmin : minEig M = c := by
    rw [minEig_of_isSymm hM_symm]
    refine le_antisymm ?_ ?_
    · let x₀ : Fin 1 → ℝ := ![1]
      have hle := hH.minEigenvalue_mul_dotProduct_le x₀
      have hx0 : x₀ ⬝ᵥ x₀ = 1 := by simp [x₀, dotProduct]
      have hxM : x₀ ⬝ᵥ M *ᵥ x₀ = c := by simp [x₀, M, dotProduct, Matrix.mulVec]
      rwa [hx0, mul_one, hxM] at hle
    · obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
      rw [← hi₀]
      let v : EuclideanSpace ℝ (Fin 1) := hH.eigenvectorBasis i₀
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
      have hv_eig : M *ᵥ v.ofLp = hH.eigenvalues i₀ • v.ofLp := by
        simpa using hH.mulVec_eigenvectorBasis i₀
      have hdot_v : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hv_norm, one_pow] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq] using hsq.symm
      have hdot_M : v.ofLp ⬝ᵥ M *ᵥ v.ofLp = hH.eigenvalues i₀ := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hdot_v, mul_one]
      have hdot_c : v.ofLp ⬝ᵥ M *ᵥ v.ofLp = c := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_v, mul_one]
      linarith
  have hnorm : ‖M‖ = c := by
    refine le_antisymm ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_of_le_one_right hc Matrix.l2_opNorm_one_le
    · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he0 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hMe0 : Matrix.toEuclideanLin M e₀ = c • e₀ := by
        ext i; fin_cases i; simp [M, e₀]
      have hle := norm_toEuclideanLin_le_opNorm M e₀
      rw [hMe0, norm_smul, Real.norm_of_nonneg hc, he0, mul_one, mul_one] at hle
      exact hle
  exact ⟨hmin, hnorm⟩

private theorem ce_zero_mem_innerLimitingSubdiff_thetaFun {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xk z : EuclideanSpace ℝ (Fin n)) {Gk : Matrix (Fin n) (Fin n) ℝ} (hGk : Gk.IsSymm)
    (hz_Pi : z ∈ PiMap B l u xk)
    (hstat : gradMap f xk + (Matrix.toEuclideanLin Gk) (z - xk) = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk) z := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    f xk + ⟪gradMap f xk, w - xk⟫_ℝ +
      (1 / 2 : ℝ) * ⟪w - xk, (Matrix.toEuclideanLin Gk) (w - xk)⟫_ℝ
  have hfd : ∀ w, HasFDerivAt q
      (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) w := fun w ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hGk)
    have hrem : ∀ h, q (w + h) - q w -
        (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) h =
        (1 / 2 : ℝ) * ⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ := fun h ↦ by
      simp only [q, show (w + h) - xk = (w - xk) + h by abel, map_add, inner_add_left,
        inner_add_right, add_apply, innerSL_apply_apply ℝ]
      rw [real_inner_comm ((Matrix.toEuclideanLin Gk) (w - xk)) h, hsym (w - xk) h]; ring
    simp_rw [hrem]; rw [Asymptotics.isLittleO_iff]; intro c hc
    let C : ℝ := (1 / 2 : ℝ) * (‖Gk‖ + 1)
    refine Metric.eventually_nhds_iff_ball.mpr ⟨c / C, div_pos hc (by positivity), fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcs : |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ| ≤ ‖Gk‖ * ‖h‖ * ‖h‖ := calc
      |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
          ≤ ‖h‖ * (‖Gk‖ * ‖h‖) := (abs_real_inner_le_norm h _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm Gk h) (norm_nonneg h))
      _ = ‖Gk‖ * ‖h‖ * ‖h‖ := by ring
    calc (1 / 2 : ℝ) * |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖Gk‖ * ‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ C * (‖h‖ * ‖h‖) := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]
      _ ≤ C * (c / C * ‖h‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)) (by positivity)
      _ = c * ‖h‖ := by field_simp [show C ≠ 0 by positivity]
  have hcont : ContinuousAt (fderiv ℝ q) z := by
    have hfd_eq : fderiv ℝ q = fun w ↦ (innerSL ℝ) (gradMap f xk +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk (w - xk)) := by
      ext1 w; rw [(hfd w).fderiv, Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Gk (w - xk)]
    rw [hfd_eq]
    exact ((innerSL ℝ).continuous.comp (continuous_const.add
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk).continuous.comp
        (continuous_id.sub continuous_const)))).continuousAt
  rw [show ThetaFun f (PiMap B l u xk) xk Gk =
      fun w ↦ VariationalAnalysis.charIndicator (PiMap B l u xk) w + (q w : EReal) from
      funext fun w ↦ by rw [thetaFun_def, add_comm],
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hfd z)
      (Filter.Eventually.of_forall fun w ↦ (hfd w).differentiableAt) hcont, ← map_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      (isClosed_PiMap B l u xk),
    ← VariationalAnalysis.mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_PiMap_iff]
  rw [hstat, sub_zero, Optimization.mem_normalCone_iff]
  exact ⟨hz_Pi, fun y _ ↦ by simp⟩

private theorem ce_PiMap_eq_boxSet_of_pos {z : EuclideanSpace ℝ (Fin 1)} (hz : 0 < z 0) :
    PiMap ce_B ce_l ce_u z = boxSet ce_l ce_u := by
  have hsupp_z : suppFinset z = Finset.univ := by
    ext i; fin_cases i; simp [mem_suppFinset_iff, hz.ne']
  have hBz0 : (matMulLin ce_B z) 0 = z 0 := by
    rw [matMulLin_apply_coord]; simp [ce_B]
  have hsupp_Bz : suppFinset (matMulLin ce_B z) = Finset.univ := by
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [mem_suppFinset_iff, hBz0]; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ hz.ne'⟩
  ext y; rw [mem_PiMap_iff, hsupp_z, hsupp_Bz]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.subset_univ _, Finset.subset_univ _⟩⟩

private theorem ce_secondOrderStatSet_eq :
    secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar) = {ce_xStar} := by
  have hxS : 0 < ce_xStar 0 := by simp [ce_xStar]
  rw [ce_PiMap_eq_boxSet_of_pos hxS]
  ext z; rw [mem_secondOrderStatSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnc, _⟩
    have hxStar_box : ce_xStar ∈ boxSet ce_l ce_u := by
      rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [ce_l, ce_u, ce_xStar]
    have hvi := (Optimization.mem_normalCone_iff.mp hnc).2 ce_xStar hxStar_box
    rw [ce_grad_f z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one] at hvi
    have hvi' : (1 - z 0) * -(3 * (z 0 - 1)) ≤ 0 := by
      simpa [ce_xStar, toLp_fin1_apply] using hvi
    have hsq : 3 * (z 0 - 1) ^ 2 ≤ 0 := by linear_combination hvi'
    have hz1 : z 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (z 0 - 1)]))
    ext i; fin_cases i; simp [ce_xStar, hz1]
  · rintro rfl
    have hbox : ce_xStar ∈ boxSet ce_l ce_u := by
      rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [ce_l, ce_u, ce_xStar]
    have hg0 : -gradMap ce_f ce_xStar = 0 := by
      rw [ce_grad_f]; ext i; fin_cases i; simp [ce_xStar]
    refine ⟨?_, ce_hess_f_posSemidef ce_xStar⟩
    rw [hg0, Optimization.mem_normalCone_iff]; exact ⟨hbox, fun _ _ ↦ by simp⟩

private theorem ce_holderErrorBound {q : ℝ} (hq : q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1) :
    IsHolderErrorBoundAt ce_f (PiMap ce_B ce_l ce_u ce_xStar) ce_xStar q := by
  have hxS : 0 < ce_xStar 0 := by simp [ce_xStar]
  have hPi_eq : PiMap ce_B ce_l ce_u ce_xStar = boxSet ce_l ce_u := ce_PiMap_eq_boxSet_of_pos hxS
  rw [isHolderErrorBoundAt_iff, ce_secondOrderStatSet_eq]
  refine ⟨Set.singleton_nonempty _, (1 / 3 : ℝ), by norm_num, (1 / 3 : ℝ), by norm_num,
    fun z ⟨hz_ball, hz_Pi⟩ ↦ ?_⟩
  rw [hPi_eq] at hz_Pi
  have hdist_le : |z 0 - 1| ≤ 1 / 3 := by
    have hb := Metric.mem_closedBall.mp hz_ball
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hb
    simpa [ce_xStar, Real.sqrt_sq_eq_abs] using hb
  have hstep_box : z - gradMap ce_f z ∈ boxSet ce_l ce_u := by
    rw [mem_boxSet_iff]; intro i; fin_cases i
    rw [ce_grad_f z]
    have ha := abs_le.mp hdist_le
    change ce_l 0 ≤ z 0 - 3 * (z 0 - 1) ∧ z 0 - 3 * (z 0 - 1) ≤ ce_u 0
    norm_num [ce_l, ce_u]; constructor <;> linarith
  have hproj : Optimization.metricProj (PiMap ce_B ce_l ce_u ce_xStar) (z - gradMap ce_f z) =
      z - gradMap ce_f z := by
    rw [hPi_eq]
    exact Optimization.metricProj_eq_self hstep_box
  have hnat : naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z = gradMap ce_f z := by
    rw [naturalResidual_def, hproj]; abel
  have hnat_norm : ‖naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z‖ = 3 * |z 0 - 1| := by
    rw [hnat, ce_grad_f, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    change |3 * (z 0 - 1)| = 3 * |z 0 - 1|
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
  have hinf_eq : Metric.infDist z ({ce_xStar} : Set (EuclideanSpace ℝ (Fin 1))) = |z 0 - 1| := by
    have hdist_eq : dist z ce_xStar = |z 0 - 1| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [ce_xStar, Real.sqrt_sq_eq_abs]
    rw [Metric.infDist_singleton, hdist_eq]
  have hnat_le1 : ‖naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z‖ ≤ 1 := by
    rw [hnat_norm]; linarith
  have hq_pos : 0 < q := lt_trans (by norm_num) hq.1
  rw [hinf_eq]
  rcases eq_or_lt_of_le (norm_nonneg (naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z)) with
    h0 | hpos
  · have hnat0 : |z 0 - 1| = 0 := by linarith [hnat_norm, h0]
    rw [hnat0, ← h0, Real.zero_rpow hq_pos.ne', mul_zero]
  · have hrpow : ‖naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z‖ ≤
        ‖naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z‖ ^ q := by
      conv_lhs => rw [← Real.rpow_one (‖naturalResidual ce_f (PiMap ce_B ce_l ce_u ce_xStar) z‖)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hnat_le1 hq.2
    linarith [hnat_norm]

private noncomputable def ce_delta (cOff : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 =>
    let δ := ce_delta cOff k
    δ * (cOff + (3 * δ) ^ (1 / 4 : ℝ)) / (3 + cOff + (3 * δ) ^ (1 / 4 : ℝ))

private theorem ce_delta_bounds {cOff : ℝ} (hc1 : 1 ≤ cOff) (_hc5 : cOff ≤ 5) (k : ℕ) :
    0 < ce_delta cOff k ∧
      ce_delta cOff k ≤ (1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ k ∧
      ce_delta cOff k ≤ 1 / 2 ∧
      (cOff / (3 + cOff)) * ce_delta cOff k ≤ ce_delta cOff (k + 1) := by
  have hq_lt1 : (cOff + 2) / (5 + cOff) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_nn : 0 ≤ (cOff + 2) / (5 + cOff) := by positivity
  have hstep_bounds : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      let δ' := δ * (cOff + (3 * δ) ^ (1 / 4 : ℝ)) / (3 + cOff + (3 * δ) ^ (1 / 4 : ℝ))
      (cOff / (3 + cOff)) * δ < δ' ∧ δ' < ((cOff + 2) / (5 + cOff)) * δ := by
    intro δ hδ0 hδ1 δ'
    have hs0 : 0 < (3 * δ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hs2 : (3 * δ) ^ (1 / 4 : ℝ) < 2 := by
      have hlt : 3 * δ < 16 := by linarith
      have hr : (3 * δ) ^ (1 / 4 : ℝ) < (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by linarith) hlt (by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hden : 0 < 3 + cOff + (3 * δ) ^ (1 / 4 : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [δ']
      rw [lt_div_iff₀ hden]
      have h1 : (cOff / (3 + cOff)) * δ * (3 + cOff + (3 * δ) ^ (1 / 4 : ℝ)) =
          δ * (cOff + (cOff / (3 + cOff)) * (3 * δ) ^ (1 / 4 : ℝ)) := by
        field_simp [show (3 + cOff : ℝ) ≠ 0 by linarith]
      rw [h1]
      have hmul_s : (cOff / (3 + cOff)) * (3 * δ) ^ (1 / 4 : ℝ) < (3 * δ) ^ (1 / 4 : ℝ) :=
        mul_lt_of_lt_one_left hs0 ((div_lt_one (by linarith)).mpr (by linarith))
      exact mul_lt_mul_of_pos_left (by linarith) hδ0
    · dsimp only [δ']
      rw [div_lt_iff₀ hden]
      have h1 : ((cOff + 2) / (5 + cOff)) * δ * (3 + cOff + (3 * δ) ^ (1 / 4 : ℝ)) -
          δ * (cOff + (3 * δ) ^ (1 / 4 : ℝ)) =
          δ * (3 * (2 - (3 * δ) ^ (1 / 4 : ℝ))) / (5 + cOff) := by
        field_simp [show (5 + cOff : ℝ) ≠ 0 by linarith]; ring
      have hdiff : 0 < δ * (3 * (2 - (3 * δ) ^ (1 / 4 : ℝ))) / (5 + cOff) := by
        have : 0 < 2 - (3 * δ) ^ (1 / 4 : ℝ) := sub_pos.mpr hs2
        positivity
      linarith
  have hmain : ∀ k : ℕ, 0 < ce_delta cOff k ∧
      ce_delta cOff k ≤ (1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ k ∧
      ce_delta cOff k ≤ 1 / 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [ce_delta], ?_, by simp [ce_delta]⟩
      simp [ce_delta]
    | succ k ih =>
      obtain ⟨hk0, hkp, hk1⟩ := ih
      obtain ⟨hlow, hhi⟩ := hstep_bounds hk0 hk1
      have hk_pos_succ : 0 < ce_delta cOff (k + 1) :=
        lt_trans (mul_pos (by positivity) hk0) hlow
      have hpow_le : ce_delta cOff (k + 1) ≤ (1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ (k + 1) := by
        calc ce_delta cOff (k + 1) ≤ ((cOff + 2) / (5 + cOff)) * ce_delta cOff k := hhi.le
          _ ≤ ((cOff + 2) / (5 + cOff)) * ((1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ k) :=
              mul_le_mul_of_nonneg_left hkp hq_nn
          _ = (1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ (k + 1) := by rw [pow_succ']; ring
      have hpow1 : ((cOff + 2) / (5 + cOff)) ^ (k + 1) ≤ 1 := pow_le_one₀ hq_nn hq_lt1.le
      exact ⟨hk_pos_succ, hpow_le, hpow_le.trans (by nlinarith)⟩
  obtain ⟨hk0, hkp, hk1⟩ := hmain k
  exact ⟨hk0, hkp, hk1, (hstep_bounds hk0 hk1).1.le⟩

private noncomputable def ce_x (cOff : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1 + ce_delta cOff k]

private noncomputable def ce_xBar (cOff : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1 + ce_delta cOff k / 4]

private noncomputable def ce_muBar_const : ℕ → ℝ := fun _ ↦ 4

private noncomputable def ce_G (cOff : ℝ) (k : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![3 + cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ)]]

private theorem ce_muBar_norm {cOff : ℝ} (hc1 : 1 ≤ cOff) (hc5 : cOff ≤ 5) (k : ℕ) :
    ‖ce_muBar_const k • (ce_x cOff k - ce_xBar cOff k)‖ = 3 * ce_delta cOff k := by
  obtain ⟨hk0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [ce_muBar_const] : 0 ≤ ce_muBar_const k)]
  have hn : ‖ce_x cOff k - ce_xBar cOff k‖ = (3 / 4 : ℝ) * ce_delta cOff k := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hx0 : ce_x cOff k 0 = 1 + ce_delta cOff k := rfl
    have hxB0 : ce_xBar cOff k 0 = 1 + ce_delta cOff k / 4 := rfl
    rw [PiLp.sub_apply, hx0, hxB0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hdiff : 1 + ce_delta cOff k - (1 + ce_delta cOff k / 4) = 3 / 4 * ce_delta cOff k := by
      ring
    rw [hdiff, abs_of_nonneg (by linarith)]
  rw [hn]; dsimp [ce_muBar_const]; ring

private theorem ce_generic_counterexample {cOff : ℝ} (hc1 : 1 ≤ cOff) (hc5 : cOff ≤ 5) :
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := ce_x cOff
    let xBar : ℕ → EuclideanSpace ℝ (Fin 1) := ce_xBar cOff
    let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ x (k + 1)
    let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ y k - x k
    let μ : ℕ → ℝ := ce_muBar_const
    let m : ℕ → ℕ := fun _ ↦ 0
    let μBar : ℕ → ℝ := ce_muBar_const
    let αSeq : ℕ → ℝ := fun _ ↦ 1
    let t : ℕ → ℕ := fun _ ↦ 0
    let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := ce_G cOff
    IsPGiPNSeq ce_f ce_B (1 / 100) (1 / 100) ce_l ce_u 3 5 2 (1 / 10) 1 1 (1 / 4) (1 / 4) 1
      (1 / 2) x xBar y d μ μBar αSeq m t G ∧
    (∃ cBar > (0 : ℝ), ∀ k, SwitchCond ce_B (x k) (xBar k) → ‖G k‖ ≤ cBar) ∧
    (∀ k, SwitchCond ce_B (x k) (xBar k) → MatrixGe (G k) (hessMat ce_f (x k))) ∧
    HessianLipAssm ce_f x ∧
    Tendsto x atTop (𝓝 ce_xStar) ∧
    ce_xStar ∈ Optimization.clusterSet x ∧
    (∀ k, 0 < Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar))) ∧
    (∀ k, minEig (hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)) = cOff ∧
      ‖hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)‖ = cOff) ∧
    ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      minEig (hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)) ≤
        C * Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar))) ∧
    ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar))) ∧
    ¬ Optimization.ConvergesQSuperlinearlyTo x ce_xStar ∧
    ∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
      ¬ (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
        ‖x (k + 1) - ce_xStar‖ ≤ C_rate * ‖x k - ce_xStar‖ ^ (q * (1 + (1 / 4 : ℝ)))) := by
  intro x xBar y d μ m μBar αSeq t G
  have hparam : PGiPNParam 0 3 5 2 (1 / 10) 1 1 (1 / 4) (1 / 4) 1 (1 / 2) := by
    rw [PGiPNParam_iff]; norm_num
  have hbox_x : ∀ k, x k ∈ boxSet ce_l ce_u := fun k ↦ by
    obtain ⟨h0, _, h1, _⟩ := ce_delta_bounds hc1 hc5 k
    rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [ce_l, ce_u, x, ce_x]; constructor <;>
      linarith
  have hbox_xBar : ∀ k, xBar k ∈ boxSet ce_l ce_u := fun k ↦ by
    obtain ⟨h0, _, h1, _⟩ := ce_delta_bounds hc1 hc5 k
    rw [mem_boxSet_iff]; intro i; fin_cases i; norm_num [ce_l, ce_u, xBar, ce_xBar]; constructor <;>
      linarith
  have hgrad_x : ∀ k, gradMap ce_f (x k) = WithLp.toLp 2 ![3 * ce_delta cOff k] := fun k ↦ by
    rw [ce_grad_f]; ext i; fin_cases i; simp [x, ce_x]
  have hsupp_pos : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z 0 →
      suppFinset z = {0} ∧ suppFinset (matMulLin ce_B z) = {0} := fun z hz ↦ by
    have hz1 : suppFinset z = {0} := by
      ext i; fin_cases i; rw [mem_suppFinset_iff]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hz.ne'⟩
    have hBz : (matMulLin ce_B z) 0 = z 0 := by
      rw [matMulLin_apply_coord]; simp [ce_B]
    have hz2 : suppFinset (matMulLin ce_B z) = {0} := by
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [mem_suppFinset_iff, hBz]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hz.ne'⟩
    exact ⟨hz1, hz2⟩
  have hsw : ∀ k, SwitchCond ce_B (x k) (xBar k) := fun k ↦ by
    obtain ⟨h0, _⟩ := ce_delta_bounds hc1 hc5 k
    have s1 := hsupp_pos (x k) (by simp [x, ce_x]; linarith)
    have s2 := hsupp_pos (xBar k) (by simp [xBar, ce_xBar]; linarith)
    rw [switchCond_iff, s1.1, s2.1, s1.2, s2.2]; exact ⟨rfl, rfl⟩
  have hB_l0 : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 ≠ 0 →
      (EuclideanSpace.l0Norm (matMulLin ce_B z) : ℝ) = 1 ∧
      (EuclideanSpace.l0Norm z : ℝ) = 1 := fun z hz ↦ by
    have hBz : (matMulLin ce_B z) 0 = z 0 := by
      rw [matMulLin_apply_coord]; simp [ce_B]
    have h1 : suppFinset z = {0} := by
      ext i; fin_cases i; rw [mem_suppFinset_iff]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hz⟩
    have h2 : suppFinset (matMulLin ce_B z) = {0} := by
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [mem_suppFinset_iff, hBz]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hz⟩
    rw [← card_suppFinset, ← card_suppFinset, h1, h2, Finset.card_singleton]; norm_num
  have hprox_xBar : ∀ k, xBar k ∈ proxMap (regFun ce_B (1 / 100) (1 / 100) ce_l ce_u)
      ((4 : ℝ) * (2 : ℝ) ^ (0 : ℕ))⁻¹
      (x k - ((4 : ℝ) * (2 : ℝ) ^ (0 : ℕ))⁻¹ • gradMap ce_f (x k)) := fun k ↦ by
    obtain ⟨h0, _, h1, _⟩ := ce_delta_bounds hc1 hc5 k
    rw [pow_zero, mul_one, mem_proxMap_iff (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)]
    have htarget : x k - (4 : ℝ)⁻¹ • gradMap ce_f (x k) = xBar k := by
      rw [hgrad_x k]; ext i; fin_cases i; simp [x, ce_x, xBar, ce_xBar]; ring
    rw [htarget]
    intro z
    by_cases hz_box : z ∈ boxSet ce_l ce_u
    · rw [regFun_of_mem ce_B (1 / 100) (1 / 100) (hbox_xBar k),
        regFun_of_mem ce_B (1 / 100) (1 / 100) hz_box,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_self, norm_zero,
        zero_pow two_ne_zero, zero_div, add_zero]
      have hxBar_l0 := hB_l0 (xBar k) (by simp [xBar, ce_xBar]; linarith)
      rw [hxBar_l0.1, hxBar_l0.2]
      by_cases hz0 : z 0 = 0
      · have hzeq : z = 0 := by ext i; fin_cases i; exact hz0
        rw [hzeq, map_zero, zero_sub, norm_neg]
        have hnx : ‖xBar k‖ ^ 2 = (1 + ce_delta cOff k / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [xBar, ce_xBar]
        have hlam : (1 / 100 : ℝ) * (EuclideanSpace.l0Norm (0 : EuclideanSpace ℝ (Fin 1)) : ℝ) +
            (1 / 100 : ℝ) * (EuclideanSpace.l0Norm (0 : EuclideanSpace ℝ (Fin 1)) : ℝ) = 0 := by
          simp
        rw [hlam, zero_add, hnx,
          show (1 + ce_delta cOff k / 4) ^ 2 / (2 * (4 : ℝ)⁻¹) =
            2 * (1 + ce_delta cOff k / 4) ^ 2 by ring]
        nlinarith [sq_nonneg (ce_delta cOff k / 4)]
      · have hzl0 := hB_l0 z hz0
        rw [hzl0.1, hzl0.2]
        have hsq : 0 ≤ ‖z - xBar k‖ ^ 2 / (2 * (4 : ℝ)⁻¹) := by positivity
        linarith
    · rw [regFun_of_notMem ce_B (1 / 100) (1 / 100) hz_box,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hdec_pg : ∀ k, objFun ce_f ce_B (1 / 100) (1 / 100) ce_l ce_u (xBar k) ≤
      objFun ce_f ce_B (1 / 100) (1 / 100) ce_l ce_u (x k) -
        ((((1 / 10 : ℝ) / 2) * ‖x k - xBar k‖ ^ 2 : ℝ) : EReal) := fun k ↦ by
    obtain ⟨h0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    rw [objFun_of_mem ce_f ce_B (1 / 100) (1 / 100) (hbox_xBar k),
      objFun_of_mem ce_f ce_B (1 / 100) (1 / 100) (hbox_x k),
      ← EReal.coe_sub, EReal.coe_le_coe_iff, objReal_def, objReal_def,
      ce_f_eq (x k), ce_f_eq (xBar k)]
    have hl_x := hB_l0 (x k) (by simp [x, ce_x]; linarith)
    have hl_xB := hB_l0 (xBar k) (by simp [xBar, ce_xBar]; linarith)
    rw [hl_x.1, hl_x.2, hl_xB.1, hl_xB.2]
    have hnorm_diff : ‖x k - xBar k‖ ^ 2 = (3 / 4 * ce_delta cOff k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, ce_x, xBar, ce_xBar]; ring
    rw [hnorm_diff]
    have hx0 : (x k) 0 = 1 + ce_delta cOff k := rfl
    have hxB0 : (xBar k) 0 = 1 + ce_delta cOff k / 4 := rfl
    rw [hx0, hxB0]
    nlinarith [sq_nonneg (ce_delta cOff k)]
  have hGk_symm : ∀ k, (G k).IsSymm := fun k ↦ by
    ext i j; fin_cases i; fin_cases j; rfl
  have hGk_sc : ∀ k, MatrixGeScalarId (G k) (1 * ‖μBar k • (x k - xBar k)‖ ^ (1 / 4 : ℝ)) :=
    fun k ↦ by
    obtain ⟨h0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    have hmu_norm : ‖μBar k • (x k - xBar k)‖ = 3 * ce_delta cOff k :=
      ce_muBar_norm hc1 hc5 k
    rw [matrixGeScalarId_def, hmu_norm, one_mul, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl),
      fun v ↦ ?_⟩
    have hmv : v 0 * ((G k - (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) 0 = (3 + cOff) * (v 0) ^ 2 := by
      simp [G, ce_G, Matrix.mulVec, dotProduct]; ring
    rw [star_trivial, dotProduct, Fin.sum_univ_one, hmv]
    nlinarith [sq_nonneg (v 0)]
  have hgrad_G_stat : ∀ k, gradMap ce_f (x k) + (Matrix.toEuclideanLin (G k)) (y k - x k) = 0 :=
    fun k ↦ by
    obtain ⟨h0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    have hs0 : 0 ≤ (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hden : 3 + cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) ≠ 0 := by linarith
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [PiLp.add_apply, hgrad_x k]
    change (WithLp.toLp 2 ![3 * ce_delta cOff k] : EuclideanSpace ℝ (Fin 1)) 0 +
      ((G k).mulVec (y k - x k).ofLp) 0 = 0
    simp [G, ce_G, Matrix.mulVec, dotProduct, y, x, ce_x, ce_delta]
    field_simp [hden]; ring
  have hnewt : ∀ k, IsInexactNewtonCond ce_f ce_B ce_l ce_u 1 (1 / 4) 1 (μBar k)
      (x k) (xBar k) (y k) (G k) := fun k ↦ by
    obtain ⟨hk0, _, hk1, hlow⟩ := ce_delta_bounds hc1 hc5 k
    obtain ⟨hk0', _, hk1', _⟩ := ce_delta_bounds hc1 hc5 (k + 1)
    have hx_pos : 0 < (x k) 0 := by simp [x, ce_x]; linarith
    have hy_box : y k ∈ boxSet ce_l ce_u := hbox_x (k + 1)
    have hy_Pi : y k ∈ PiMap ce_B ce_l ce_u (x k) := by
      rw [ce_PiMap_eq_boxSet_of_pos hx_pos]; exact hy_box
    have hx_Pi : x k ∈ PiMap ce_B ce_l ce_u (x k) := self_mem_PiMap (hbox_x k)
    rw [isInexactNewtonCond_def]
    refine ⟨hGk_sc k, ?_, 0,
      ce_zero_mem_innerLimitingSubdiff_thetaFun ce_f ce_B ce_l ce_u (x k) (y k) (hGk_symm k) hy_Pi
        (hgrad_G_stat k), ?_⟩
    · rw [thetaFun_of_mem ce_f (x k) (G k) hy_Pi, thetaFun_of_mem ce_f (x k) (G k) hx_Pi,
        ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      simp only [sub_self, inner_zero_right, map_zero, mul_zero, add_zero]
      have hsub_grad : (Matrix.toEuclideanLin (G k)) (y k - x k) = -gradMap ce_f (x k) :=
        eq_neg_of_add_eq_zero_right (hgrad_G_stat k)
      rw [hsub_grad, inner_neg_right, real_inner_comm (y k - x k) (gradMap ce_f (x k))]
      have hquad : 0 ≤ ⟪y k - x k, (Matrix.toEuclideanLin (G k)) (y k - x k)⟫_ℝ :=
        le_trans (by positivity) ((hGk_sc k).le_inner (y k - x k))
      rw [hsub_grad, inner_neg_right] at hquad
      linarith
    · rw [norm_zero]; dsimp [μBar, ce_muBar_const]; positivity
  have hnt_step : ∀ k, IsNewtonLineSearchStep ce_f (1 / 4) (1 / 2) (t k) (x k) (y k) (d k) :=
    fun k ↦ by
    obtain ⟨hk0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    have hs0 : 0 ≤ (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hden : 3 + cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) ≠ 0 := by linarith
    rw [isNewtonLineSearchStep_def]
    refine ⟨rfl, ?_, fun t' ht' ↦ absurd ht' (Nat.not_lt_zero t')⟩
    simp only [t, pow_zero, one_smul, mul_one, d, add_sub_cancel, ce_f_eq (y k), ce_f_eq (x k)]
    have hy0 : y k 0 - 1 = ce_delta cOff (k + 1) := by simp [y, x, ce_x]
    have hx0 : x k 0 - 1 = ce_delta cOff k := by simp [x, ce_x]
    have hin : ⟪gradMap ce_f (x k), y k - x k⟫_ℝ =
        3 * ce_delta cOff k * (ce_delta cOff (k + 1) - ce_delta cOff k) := by
      rw [hgrad_x k, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_one]
      have hx_eq : (x k) 0 = 1 + ce_delta cOff k := rfl
      have hy_eq : (y k) 0 = 1 + ce_delta cOff (k + 1) := rfl
      change (y k - x k) 0 * (3 * ce_delta cOff k) = _
      rw [PiLp.sub_apply, hy_eq, hx_eq]; ring
    rw [hy0, hx0, hin]
    have hce_id : ce_delta cOff (k + 1) - ce_delta cOff k =
        -3 * ce_delta cOff k / (3 + cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ)) := by
      simp only [ce_delta]; field_simp [hden]; ring
    have hsub_le : (3 / 2 : ℝ) * ce_delta cOff (k + 1) ^ 2 ≤
        (3 / 2 : ℝ) * ce_delta cOff k ^ 2 +
          (1 / 4 : ℝ) * (3 * ce_delta cOff k * (ce_delta cOff (k + 1) - ce_delta cOff k)) := by
      let s := (3 * ce_delta cOff k) ^ (1 / 4 : ℝ)
      let g := 3 + cOff + s
      have hg_pos : 0 < g := by dsimp [g, s]; linarith
      have hce_ratio : ce_delta cOff (k + 1) = ce_delta cOff k * (cOff + s) / g := rfl
      have hce_id' : ce_delta cOff k * (cOff + s) / g - ce_delta cOff k =
          -3 * ce_delta cOff k / g := hce_id
      have hdiff_id : (3 / 2 : ℝ) * ce_delta cOff k ^ 2 +
            (1 / 4 : ℝ) * (3 * ce_delta cOff k * (ce_delta cOff (k + 1) - ce_delta cOff k)) -
            (3 / 2 : ℝ) * ce_delta cOff (k + 1) ^ 2 =
          (3 * ce_delta cOff k ^ 2 / (4 * g ^ 2)) * (9 + 9 * (cOff + s)) := by
        rw [hce_ratio, hce_id']
        have hd : 2 * g ^ 2 - 3 * g - 2 * (cOff + s) ^ 2 = 9 + 9 * (cOff + s) := by
          dsimp [g]; ring
        field_simp [hg_pos.ne']
        nlinarith [hd]
      have hpos : 0 ≤ (3 * ce_delta cOff k ^ 2 / (4 * g ^ 2)) * (9 + 9 * (cOff + s)) := by
        have : 0 ≤ cOff + s := by dsimp [s]; linarith
        positivity
      linarith
    exact hsub_le
  have hseq : IsPGiPNSeq ce_f ce_B (1 / 100) (1 / 100) ce_l ce_u 3 5 2 (1 / 10) 1 1 (1 / 4)
      (1 / 4) 1 (1 / 2) x xBar y d μ μBar αSeq m t G := by
    rw [isPGiPNSeq_def]
    refine ⟨hparam, hbox_x 0, fun k ↦ ?_⟩
    obtain ⟨hk0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    have hne : x k ≠ xBar k := fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
      simp [x, ce_x, xBar, ce_xBar] at h0; linarith
    refine ⟨?_, by simp [μ, μBar, m, ce_muBar_const], hne,
      fun _ ↦ ⟨hnewt k, hnt_step k, by simp [αSeq, t], by simp [αSeq, d, y]⟩,
      fun hnsw ↦ absurd (hsw k) hnsw⟩
    rw [isPGLineSearchStep_def]
    exact ⟨⟨by norm_num [μ, ce_muBar_const], by norm_num [μ, ce_muBar_const]⟩,
      hprox_xBar k, hdec_pg k, fun m' hm' ↦ absurd hm' (Nat.not_lt_zero m')⟩
  have hcBar : ∃ cBar > (0 : ℝ), ∀ k, SwitchCond ce_B (x k) (xBar k) → ‖G k‖ ≤ cBar := by
    refine ⟨3 + cOff + 2, by linarith, fun k _ ↦ ?_⟩
    obtain ⟨hk0, _, hk1, _⟩ := ce_delta_bounds hc1 hc5 k
    have hs0 : 0 ≤ (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hs2 : (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) < 2 := by
      have hr := Real.rpow_lt_rpow (by linarith : 0 ≤ 3 * ce_delta cOff k)
        (by linarith : 3 * ce_delta cOff k < 16) (by norm_num : (0 : ℝ) < 1 / 4)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hG_sc : G k = (3 + cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [G, ce_G]
    rw [hG_sc, (ce_minEig_and_norm_scalar_fin1 (by linarith)).2]
    linarith
  have hG_hess : ∀ k, SwitchCond ce_B (x k) (xBar k) → MatrixGe (G k) (hessMat ce_f (x k)) :=
    fun k _ ↦ by
    obtain ⟨hk0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    have hs0 : 0 ≤ (3 * ce_delta cOff k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [matrixGe_def, ce_hess_f (x k), Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl),
      fun v ↦ ?_⟩
    have hmv : v 0 * ((G k - Matrix.of ![![(3 : ℝ)]]) *ᵥ v) 0 =
        (cOff + (3 * ce_delta cOff k) ^ (1 / 4 : ℝ)) * (v 0) ^ 2 := by
      simp [G, ce_G, Matrix.mulVec, dotProduct]; ring
    rw [star_trivial, dotProduct, Fin.sum_univ_one, hmv]
    nlinarith [sq_nonneg (v 0)]
  have hLipAssm : HessianLipAssm ce_f x := by
    rw [hessianLipAssm_iff]
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun z _ ↦ ⟨0, Set.univ, Filter.univ_mem, ?_⟩⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a _ b _
    rw [ce_hess_f a, ce_hess_f b, dist_self]; positivity
  have hdelta_lim : Tendsto (ce_delta cOff) atTop (𝓝 0) := by
    have hq_ge0 : 0 ≤ (cOff + 2) / (5 + cOff) := by positivity
    have hq_lt1 : (cOff + 2) / (5 + cOff) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((cOff + 2) / (5 + cOff)) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_ge0 hq_lt1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun k ↦ (ce_delta_bounds hc1 hc5 k).1.le) (fun k ↦ (ce_delta_bounds hc1 hc5 k).2.1)
  have hnorm_x : ∀ k, ‖x k - ce_xStar‖ = ce_delta cOff k := fun k ↦ by
    obtain ⟨hk0, _, _, _⟩ := ce_delta_bounds hc1 hc5 k
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [x, ce_x, ce_xStar, Real.sqrt_sq_eq_abs, abs_of_pos hk0]
  have hx_lim : Tendsto x atTop (𝓝 ce_xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [hnorm_x] using hdelta_lim
  have hxStar_cl : ce_xStar ∈ Optimization.clusterSet x :=
    Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt
  have hinf_eq : ∀ k,
      Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar)) =
        ce_delta cOff k := fun k ↦ by
    rw [ce_secondOrderStatSet_eq, Metric.infDist_singleton, dist_eq_norm, hnorm_x k]
  have hinf_pos : ∀ k,
      0 < Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar)) :=
    fun k ↦ by rw [hinf_eq k]; exact (ce_delta_bounds hc1 hc5 k).1
  have hLam_eq : ∀ k, hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4) =
      cOff • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    rw [hessErrorTerm_def, show μBar k • (x k - xBar k) =
        ce_muBar_const k • (ce_x cOff k - ce_xBar cOff k) from rfl,
      ce_muBar_norm hc1 hc5 k, one_mul, ce_hess_f (x k)]
    ext i j; fin_cases i; fin_cases j; simp [G, ce_G]; ring
  have hLam_vals : ∀ k, minEig (hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)) = cOff ∧
      ‖hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)‖ = cOff := fun k ↦ by
    rw [hLam_eq k]; exact ce_minEig_and_norm_scalar_fin1 (by linarith)
  have hno_O_min : ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      minEig (hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)) ≤
        C * Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar))) := by
    rintro ⟨C, hC, hev⟩
    have hlt := hdelta_lim.eventually (Iio_mem_nhds (div_pos (by linarith : 0 < cOff) hC))
    obtain ⟨k, hle, hk_lt⟩ := (hev.and hlt).exists
    rw [(hLam_vals k).1, hinf_eq k] at hle
    have hcontra : C * ce_delta cOff k < cOff := (lt_div_iff₀' hC).mp hk_lt
    linarith
  have hno_O_norm : ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
      ‖hessErrorTerm G k x xBar μBar ce_f 1 (1 / 4)‖ ≤
        C * Metric.infDist (x k) (secondOrderStatSet ce_f (PiMap ce_B ce_l ce_u ce_xStar))) := by
    rintro ⟨C, hC, hev⟩
    have hlt := hdelta_lim.eventually (Iio_mem_nhds (div_pos (by linarith : 0 < cOff) hC))
    obtain ⟨k, hle, hk_lt⟩ := (hev.and hlt).exists
    rw [(hLam_vals k).2, hinf_eq k] at hle
    have hcontra : C * ce_delta cOff k < cOff := (lt_div_iff₀' hC).mp hk_lt
    linarith
  have hno_qsl : ¬ Optimization.ConvergesQSuperlinearlyTo x ce_xStar := by
    intro hqsl
    have hx_ne : ∀ᶠ k in atTop, x k ≠ ce_xStar := Eventually.of_forall fun k h0 ↦ by
      have hnk := hnorm_x k
      rw [h0, sub_self, norm_zero] at hnk
      linarith [(ce_delta_bounds hc1 hc5 k).1]
    have htend : Tendsto (fun k ↦ ‖x (k + 1) - ce_xStar‖ / ‖x k - ce_xStar‖) atTop (𝓝 0) :=
      (Optimization.convergesQSuperlinearlyTo_iff_tendsto_norm_div hx_ne).mp hqsl
    have hev := htend.eventually (Iio_mem_nhds (by positivity : 0 < cOff / (3 + cOff)))
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨hk0, _, _, hlow⟩ := ce_delta_bounds hc1 hc5 k
    rw [hnorm_x (k + 1), hnorm_x k] at hk
    linarith [(div_lt_iff₀ hk0).mp hk]
  have hno_rate : ∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
      ¬ (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
        ‖x (k + 1) - ce_xStar‖ ≤ C_rate * ‖x k - ce_xStar‖ ^ (q * (1 + (1 / 4 : ℝ)))) := by
    rintro q ⟨hq_gt, _⟩ ⟨C_rate, hC_pos, hev⟩
    have hp_gt : 1 < q * (1 + (1 / 4 : ℝ)) := by nlinarith
    have hp_sub_pos : 0 < q * (1 + (1 / 4 : ℝ)) - 1 := sub_pos.mpr hp_gt
    have hrpow_lim : Tendsto (fun k ↦ C_rate * ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1))
        atTop (𝓝 0) := by
      have hp := (Real.continuousAt_rpow_const 0 (q * (1 + (1 / 4 : ℝ)) - 1)
        (Or.inr hp_sub_pos.le)).tendsto.comp hdelta_lim
      rw [Real.zero_rpow hp_sub_pos.ne'] at hp
      simpa using tendsto_const_nhds.mul hp
    have hlt := hrpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < cOff / (3 + cOff)))
    obtain ⟨k, hle, hk_lt⟩ := (hev.and hlt).exists
    obtain ⟨hk0, _, _, hlow⟩ := ce_delta_bounds hc1 hc5 k
    rw [hnorm_x (k + 1), hnorm_x k] at hle
    have hp_split : ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ))) =
        ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1) * ce_delta cOff k := by
      calc ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)))
          = ce_delta cOff k ^ ((q * (1 + (1 / 4 : ℝ)) - 1) + 1) := by ring_nf
        _ = ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1) * ce_delta cOff k ^ (1 : ℝ) :=
            Real.rpow_add hk0 _ _
        _ = ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1) * ce_delta cOff k := by
            rw [Real.rpow_one]
    rw [hp_split] at hle
    have hlt2 : C_rate * (ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1) * ce_delta cOff k) <
        (cOff / (3 + cOff)) * ce_delta cOff k := by
      have : C_rate * ce_delta cOff k ^ (q * (1 + (1 / 4 : ℝ)) - 1) < cOff / (3 + cOff) := hk_lt
      nlinarith
    linarith
  exact ⟨hseq, hcBar, hG_hess, hLipAssm, hx_lim, hxStar_cl, hinf_pos, hLam_vals,
    hno_O_min, hno_O_norm, hno_qsl, hno_rate⟩

end CounterexampleHelpers

section CounterexampleTheorems

/-- **Counterexample to literal `\eqref{first-regterm}` and Theorem 5.2 for `G_k^2`**
(`main.tex:960-968`): exhibits `n = 1, m = 2, p = 1` with separable `C²` quadratic `h` whose
Hessian `diag(1, -1)` is globally Lipschitz, `f(x) = h(Ax - b) = (3/2)(x - 1)²` (`∇²f(x) = !![3]
≻ 0`), and a valid `IsPGiPNSeq` using `G_k = hessApprox2` satisfying `HessianLipAssm f x`,
`x → xStar`, and `IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` for every
`q ∈ (1 / (1 + σ), 1]`, for which `hessErrorTerm` stays constant `!![1]` (failing
`\eqref{first-regterm}`) and `x` converges only Q-linearly
(`1 / 4 ≤ ‖x_{k+1} - x*‖ / ‖x_k - x*‖ < 1 / 2`), failing
`Optimization.ConvergesQSuperlinearlyTo x xStar` and every order `q * (1 + σ)`.
-/
theorem hessApprox2_regterm_and_slconverge_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (l u : EuclideanSpace ℝ (Fin 1)) (x xBar y d : ℕ → EuclideanSpace ℝ (Fin 1))
      (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ h (matMulLin A z - b)
      (∀ z, h z = (1 / 2 : ℝ) * (z 0) ^ 2 - (1 / 2 : ℝ) * (z 1) ^ 2) ∧
      ContDiff ℝ 2 h ∧ ContDiff ℝ 2 f ∧
      (∀ z, (hessMat f z).PosSemidef) ∧
      (∀ i, l i ≤ 0) ∧ (∀ i, 0 ≤ u i) ∧
      IsPGiPNSeq f B (1 / 100) (1 / 100) l u 3 5 2 (1 / 10) 1 1 (1 / 4) (1 / 4) 1 (1 / 2)
        x xBar y d μ μBar αSeq m t G ∧
      (∀ k, G k = hessApprox2 h A b 1 (1 / 4) (μBar k) (x k) (xBar k)) ∧
      (∃ cBar > (0 : ℝ), ∀ k, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) ∧
      (∀ k, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k))) ∧
      HessianLipAssm f x ∧
      Tendsto x atTop (𝓝 xStar) ∧
      xStar ∈ Optimization.clusterSet x ∧
      (∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
        IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q) ∧
      (∀ k, 0 < Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      (∀ k, minEig (hessErrorTerm G k x xBar μBar f 1 (1 / 4)) = 1 ∧
        ‖hessErrorTerm G k x xBar μBar f 1 (1 / 4)‖ = 1) ∧
      ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
        minEig (hessErrorTerm G k x xBar μBar f 1 (1 / 4)) ≤
          C * Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
        ‖hessErrorTerm G k x xBar μBar f 1 (1 / 4)‖ ≤
          C * Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo x xStar ∧
      ∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
        ¬ (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
          ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + (1 / 4 : ℝ)))) := by
  obtain ⟨hseq, hcBar, hG_hess, hLipAssm, hx_lim, hxStar_cl, hinf_pos, hLam_vals,
    hno_O_min, hno_O_norm, hno_qsl, hno_rate⟩ := ce_generic_counterexample (cOff := 1) le_rfl
    (by norm_num)
  have hG_eq : ∀ k, ce_G 1 k = hessApprox2 ce_h ce_A ce_b 1 (1 / 4) (ce_muBar_const k)
      (ce_x 1 k) (ce_xBar 1 k) := fun k ↦ by
    rw [hessApprox2_def, ce_hess_h, ce_posPartMat_D,
      ce_muBar_norm (cOff := 1) le_rfl (by norm_num) k, one_mul]
    ext i j; fin_cases i; fin_cases j
    simp [ce_G, ce_A, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]; ring
  exact ⟨ce_h, ce_A, ce_b, ce_B, ce_l, ce_u, ce_x 1, ce_xBar 1, fun k ↦ ce_x 1 (k + 1),
    fun k ↦ ce_x 1 (k + 1) - ce_x 1 k, ce_muBar_const, ce_muBar_const, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 0, ce_G 1, ce_xStar, fun _ ↦ rfl, ce_h_contDiff, ce_f_contDiff,
    ce_hess_f_posSemidef, fun i ↦ by fin_cases i; norm_num [ce_l],
    fun i ↦ by fin_cases i; norm_num [ce_u], hseq, hG_eq, hcBar, hG_hess, hLipAssm, hx_lim,
    hxStar_cl, fun q hq ↦ ce_holderErrorBound hq, hinf_pos, hLam_vals, hno_O_min, hno_O_norm,
    hno_qsl, hno_rate⟩

/-- **Counterexample to literal `\eqref{first-regterm}` and Theorem 5.2 for `G_k^1`**
(`main.tex:960-968`): exhibits `n = 1, m = 2, p = 1` with separable `C²` quadratic `h` (`∇²h =
diag(1, -1)`), `f(x) = h(Ax - b) = (3/2)(x - 1)²` (`∇²f(x) = !![3] ≻ 0`), and a valid
`IsPGiPNSeq` using `G_k = hessApprox1` (`b₂ = 1`) satisfying `HessianLipAssm f x`, `x → xStar`,
and `IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q` for every `q ∈ (1 / (1 + σ), 1]`, for
which `hessErrorTerm` stays constant `!![5]` (failing `\eqref{first-regterm}`) and `x` converges
only Q-linearly (`5 / 8 ≤ ‖x_{k+1} - x*‖ / ‖x_k - x*‖ < 7 / 10`), failing
`ConvergesQSuperlinearlyTo` and every order `q * (1 + σ)`. -/
theorem hessApprox1_regterm_and_slconverge_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (l u : EuclideanSpace ℝ (Fin 1)) (x xBar y d : ℕ → EuclideanSpace ℝ (Fin 1))
      (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ h (matMulLin A z - b)
      (∀ z, h z = (1 / 2 : ℝ) * (z 0) ^ 2 - (1 / 2 : ℝ) * (z 1) ^ 2) ∧
      ContDiff ℝ 2 h ∧ ContDiff ℝ 2 f ∧
      (∀ z, (hessMat f z).PosSemidef) ∧
      (∀ i, l i ≤ 0) ∧ (∀ i, 0 ≤ u i) ∧
      IsPGiPNSeq f B (1 / 100) (1 / 100) l u 3 5 2 (1 / 10) 1 1 (1 / 4) (1 / 4) 1 (1 / 2)
        x xBar y d μ μBar αSeq m t G ∧
      (∀ k, G k = hessApprox1 h A b f 1 1 (1 / 4) (μBar k) (x k) (xBar k)) ∧
      (∃ cBar > (0 : ℝ), ∀ k, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) ∧
      (∀ k, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k))) ∧
      HessianLipAssm f x ∧
      Tendsto x atTop (𝓝 xStar) ∧
      xStar ∈ Optimization.clusterSet x ∧
      (∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
        IsHolderErrorBoundAt f (PiMap B l u xStar) xStar q) ∧
      (∀ k, 0 < Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      (∀ k, minEig (hessErrorTerm G k x xBar μBar f 1 (1 / 4)) = 5 ∧
        ‖hessErrorTerm G k x xBar μBar f 1 (1 / 4)‖ = 5) ∧
      ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
        minEig (hessErrorTerm G k x xBar μBar f 1 (1 / 4)) ≤
          C * Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      ¬ (∃ C > (0 : ℝ), ∀ᶠ k in atTop,
        ‖hessErrorTerm G k x xBar μBar f 1 (1 / 4)‖ ≤
          C * Metric.infDist (x k) (secondOrderStatSet f (PiMap B l u xStar))) ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo x xStar ∧
      ∀ q ∈ Set.Ioc (1 / (1 + (1 / 4 : ℝ))) 1,
        ¬ (∃ C_rate > (0 : ℝ), ∀ᶠ k in atTop,
          ‖x (k + 1) - xStar‖ ≤ C_rate * ‖x k - xStar‖ ^ (q * (1 + (1 / 4 : ℝ)))) := by
  obtain ⟨hseq, hcBar, hG_hess, hLipAssm, hx_lim, hxStar_cl, hinf_pos, hLam_vals,
    hno_O_min, hno_O_norm, hno_qsl, hno_rate⟩ := ce_generic_counterexample (cOff := 5)
    (by norm_num) le_rfl
  have hG_eq : ∀ k, ce_G 5 k = hessApprox1 ce_h ce_A ce_b ce_f 1 1 (1 / 4) (ce_muBar_const k)
      (ce_x 5 k) (ce_xBar 5 k) := fun k ↦ by
    rw [hessApprox1_def, ce_hess_f (ce_x 5 k), ce_hess_h, ce_minEig_D,
      ce_muBar_norm (cOff := 5) (by norm_num) le_rfl k, one_mul]
    ext i j; fin_cases i; fin_cases j
    simp [ce_G, ce_A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  exact ⟨ce_h, ce_A, ce_b, ce_B, ce_l, ce_u, ce_x 5, ce_xBar 5, fun k ↦ ce_x 5 (k + 1),
    fun k ↦ ce_x 5 (k + 1) - ce_x 5 k, ce_muBar_const, ce_muBar_const, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 0, ce_G 5, ce_xStar, fun _ ↦ rfl, ce_h_contDiff, ce_f_contDiff,
    ce_hess_f_posSemidef, fun i ↦ by fin_cases i; norm_num [ce_l],
    fun i ↦ by fin_cases i; norm_num [ce_u], hseq, hG_eq, hcBar, hG_hess, hLipAssm, hx_lim,
    hxStar_cl, fun q hq ↦ ce_holderErrorBound hq, hinf_pos, hLam_vals, hno_O_min, hno_O_norm,
    hno_qsl, hno_rate⟩

end CounterexampleTheorems

end Papers.arxiv_2312_15718
