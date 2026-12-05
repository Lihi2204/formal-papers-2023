module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.ErrataHelpers
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Formal Counterexamples to Errata 1 and 2

Formal disproofs (under standard Lean axioms only) of the first two repairable discrepancies in
`arXiv:2308.10303v1`:

* `erratum1_printed_subquadratic_disproof` (`main.tex:181-182`, Theorem 2 `\eqref{p<2}`):
  the printed subquadratic hypothesis carries factor `p - 1 + β` instead of `1 / (p - 1 + β)`.
* `erratum2_corollary3_printed_V_disproof` (`main.tex:230, 234`, Corollary 3 & Remark):
  the printed remainder `V = C |∇ρ| / ρ` admits a positive subsolution even when the Hardy
  constant is sharp; the repaired potential is `V = C |∇ρ|^p / ρ^p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

/-- **Erratum 1** (`main.tex:181-182`, Theorem 2 `\eqref{p<2}`): on `ℍ^1` with `p = 3/2`,
`α = 0`, `β = 3/2`, the weight `ρ(x) = x_0^{1/6}` satisfies all standing hypotheses of Theorem 2
(`1 < p < 2`, `ρ > 0`, `WeakSuperharmonicWeight`) AND the printed subquadratic condition
`PrintedWeakSubquadraticWeight` (factor `p - 1 + β = 2`), yet fails the repaired condition
`WeakSubquadraticWeight` (factor `1 / (p - 1 + β) = 1/2`). -/
theorem erratum1_printed_subquadratic_disproof :
    let Ω := halfSpace 1 (le_refl 1)
    let p : ℝ := 3 / 2
    let α : ℝ := 0
    let β : ℝ := 3 / 2
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ (1 / 6 : ℝ)
    (1 < p ∧ p < 2) ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧
    WeakSuperharmonicWeight (𝓡 1) Ω p α β ρ ∧
    PrintedWeakSubquadraticWeight (𝓡 1) Ω p α β ρ ∧
    ¬ WeakSubquadraticWeight (𝓡 1) Ω p α β ρ := by
  dsimp only
  set Ω := halfSpace 1 (le_refl 1)
  set p : ℝ := 3 / 2
  set α : ℝ := 0
  set β : ℝ := 3 / 2
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ (1 / 6 : ℝ)
  have hΩ : IsOpen Ω := isOpen_halfSpace 1 (le_refl 1)
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), lastCoord 1 (le_refl 1) x = x 0 := fun x ↦ by
    simpa only [lastCoord_apply] using
      congrArg x.ofLp (Fin.ext rfl : (⟨1 - 1, by omega⟩ : Fin 1) = 0)
  have hmem : ∀ x, x ∈ Ω ↔ 0 < x 0 := fun x ↦ by
    rw [mem_halfSpace_iff 1 (le_refl 1) x, hcoord x]
  have hn1 : ‖lastBasisVec 1 (le_refl 1)‖ = 1 := by
    rw [lastBasisVec_def]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ Real.rpow_pos_of_pos ((hmem x).mp hx) _
  have hgrad_ρ : ∀ x ∈ Ω, gradient ρ x =
      ((1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ)) • lastBasisVec 1 (le_refl 1) := fun x hx ↦ by
    have hxpos : 0 < x 0 := (hmem x).mp hx
    have hfd : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 6 : ℝ))
        ((1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ)) (x 0) := by
      convert Real.hasDerivAt_rpow_const (p := (1 / 6 : ℝ)) (Or.inl hxpos.ne') using 1
      norm_num
    rw [gradient_comp_coord0 hfd.differentiableAt, hfd.deriv]
  have hnorm_ρ : ∀ x ∈ Ω, ‖mgradient (𝓡 1) ρ x‖ =
      (1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ) := fun x hx ↦ by
    have hxpos : 0 < x 0 := (hmem x).mp hx
    rw [norm_mgradient_euclidean, hgrad_ρ x hx, norm_smul, Real.norm_of_nonneg (by positivity),
      hn1, mul_one]
  -- Green's identity `∫_Ω ξ' (x 0)^γ = -γ ∫_Ω ξ (x 0)^(γ - 1)` for `ξ ∈ C_c^1(Ω)`
  have hgreen1 : ∀ (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 1) → ℝ), IsCc1On (𝓡 1) Ω ξ →
      ∫ x in Ω, inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) * (x 0) ^ γ ∂volume =
        (-γ) * ∫ x in Ω, ξ x * (x 0) ^ (γ - 1) ∂volume := by
    intro γ ξ hξ
    let Z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (x 0) ^ γ • lastBasisVec 1 (le_refl 1)
    have hZ_cd : ContDiffOn ℝ 1 Z Ω := fun x hx ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt).rpow contDiffAt_const
        ((hmem x).mp hx).ne').smul contDiffAt_const).contDiffWithinAt
    have hgr := greens_formula_euclidean_on_open hΩ hξ hZ_cd
    have hlhs : ∫ x in Ω, inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) * (x 0) ^ γ ∂volume =
        ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      change inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) * (x 0) ^ γ =
        inner ℝ (gradient ξ x) ((x 0) ^ γ • lastBasisVec 1 (le_refl 1))
      rw [real_inner_smul_right, mul_comm]
    have hdiv : ∀ x ∈ Ω, divergence (𝓡 1) (fun y ↦ (Z y : TangentSpace (𝓡 1) y)) x =
        γ * (x 0) ^ (γ - 1) := fun x hx ↦ by
      have hxpos : 0 < x 0 := (hmem x).mp hx
      have hf_hfd := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hxpos.ne')).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      have hfd := hf_hfd.smul_const (lastBasisVec 1 (le_refl 1))
      have hfd' : HasFDerivAt Z
          (((γ * (x 0) ^ (γ - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
            (lastBasisVec 1 (le_refl 1))) x := hfd
      rw [divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin 1))
        hfd'.differentiableAt, hfd'.fderiv]
      let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, Fin.sum_univ_one]
      have hb0 : b 0 = lastBasisVec 1 (le_refl 1) := by
        simp [b, EuclideanSpace.basisFun_apply, lastBasisVec_def]
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hb0, b.repr_self,
        Finsupp.single_eq_same, mul_one, hb0]
      have h1 : (lastBasisVec 1 (le_refl 1)) 0 = 1 := by
        have heq : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = lastBasisVec 1 (le_refl 1) := by
          rw [lastBasisVec_def]; congr 1
        have h2 : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            (lastBasisVec 1 (le_refl 1)) = 1 := by
          rw [heq, real_inner_self_eq_norm_sq, hn1, one_pow]
        simpa [EuclideanSpace.inner_single_left] using h2
      change (γ * (x 0) ^ (γ - 1)) * (lastBasisVec 1 (le_refl 1)) 0 = _
      rw [h1, mul_one]
    rw [hlhs, hgr, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [hdiv x hx]; ring
  have hpGrad_eq : ∀ x ∈ Ω,
      ‖gradient ρ x‖ ^ (p - 2) • gradient ρ x =
        ((1 / 6 : ℝ) ^ (1 / 2 : ℝ) * (x 0) ^ (-5 / 12 : ℝ)) • lastBasisVec 1 (le_refl 1) :=
    fun x hx ↦ by
      have hxpos : 0 < x 0 := (hmem x).mp hx
      have hng : ‖gradient ρ x‖ = (1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ) := by
        rw [← norm_mgradient_euclidean, hnorm_ρ x hx]
      rw [hng, hgrad_ρ x hx, smul_smul]
      congr 1
      rw [show ((1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ)) ^ (p - 2) *
            ((1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ)) =
          ((1 / 6 : ℝ) * (x 0) ^ (-5 / 6 : ℝ)) ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_add_one (by positivity)]; simp only [p]; norm_num,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxpos.le _),
        ← Real.rpow_mul hxpos.le]
      norm_num
  have hsup : WeakSuperharmonicWeight (𝓡 1) Ω p α β ρ := by
    rw [weakSuperharmonicWeight_iff]
    intro ξ hξ hξ_nn
    rw [riemannianVolume_euclideanSpace]
    have hL : ∫ x in Ω, inner ℝ (mgradient (𝓡 1) ξ x) (pGradientField (𝓡 1) p ρ x) *
          ρ x ^ (-p + 1 + α) ∂volume =
        (1 / 6 : ℝ) ^ (1 / 2 : ℝ) * ∫ x in Ω, inner ℝ (gradient ξ x)
          (lastBasisVec 1 (le_refl 1)) * (x 0) ^ (-1 / 2 : ℝ) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hxpos : 0 < x 0 := (hmem x).mp hx
      rw [inner_tangentSpace_vectorSpace, mgradient_euclidean_eq_gradient,
        pGradientField_euclidean_eq]
      change inner ℝ (gradient ξ x) (‖gradient ρ x‖ ^ (p - 2) • gradient ρ x) *
          ρ x ^ (-p + 1 + α) = _
      rw [hpGrad_eq x hx, real_inner_smul_right]
      have hr : ρ x ^ (-p + 1 + α) = (x 0) ^ (-1 / 12 : ℝ) := by
        simp only [ρ, p, α]; rw [← Real.rpow_mul hxpos.le]; norm_num
      rw [hr]
      have hadd : (x 0) ^ (-5 / 12 : ℝ) * (x 0) ^ (-1 / 12 : ℝ) = (x 0) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      calc ((1 / 6 : ℝ) ^ (1 / 2 : ℝ) * (x 0) ^ (-5 / 12 : ℝ)) *
              inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) *
              (x 0) ^ (-1 / 12 : ℝ)
          = (1 / 6 : ℝ) ^ (1 / 2 : ℝ) *
              (inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) *
                ((x 0) ^ (-5 / 12 : ℝ) * (x 0) ^ (-1 / 12 : ℝ))) := by ring
        _ = _ := by rw [hadd]
    have hR : ∫ x in Ω, (‖mgradient (𝓡 1) ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x ∂volume =
        (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Ω, ξ x * (x 0) ^ (-3 / 2 : ℝ) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hxpos : 0 < x 0 := (hmem x).mp hx
      rw [hnorm_ρ x hx, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxpos.le _),
        ← Real.rpow_mul hxpos.le]
      simp only [ρ, p, α]
      rw [← Real.rpow_mul hxpos.le, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
      have hadd : (x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ)) * (x 0) ^ (-((1 / 6 : ℝ) * (3 / 2 - 0))) =
          (x 0) ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      calc ((1 / 6 : ℝ) ^ (3 / 2 : ℝ) * (x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ))) *
              (x 0) ^ (-((1 / 6 : ℝ) * (3 / 2 - 0))) * ξ x
          = (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * (ξ x * ((x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ)) *
              (x 0) ^ (-((1 / 6 : ℝ) * (3 / 2 - 0))))) := by ring
        _ = _ := by rw [hadd]
    rw [hL, hR, hgreen1 (-1 / 2 : ℝ) ξ hξ, show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    have hnn : 0 ≤ ∫ x in Ω, ξ x * (x 0) ^ (-3 / 2 : ℝ) ∂volume :=
      setIntegral_nonneg hΩ.measurableSet fun x hx ↦
        mul_nonneg (hξ_nn x hx) (Real.rpow_nonneg ((hmem x).mp hx).le _)
    have h6 : (1 / 6 : ℝ) ^ (3 / 2 : ℝ) = (1 / 6 : ℝ) ^ (1 / 2 : ℝ) * (1 / 6 : ℝ) := by
      rw [← Real.rpow_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)]; norm_num
    have h6pos : 0 ≤ (1 / 6 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [h6]
    have hc : 1 / (p - 1 + β) = 1 / 2 := by simp only [p, β]; norm_num
    rw [hc]; nlinarith
  have hsub_id : ∀ ξ : EuclideanSpace ℝ (Fin 1) → ℝ, IsCc1On (𝓡 1) Ω ξ →
      ∫ x in Ω, inner ℝ (mgradient (𝓡 1) ξ x) (pGradientField (𝓡 1) p ρ x) *
          ρ x ^ (α + β) ∂volume =
        ∫ x in Ω, (‖mgradient (𝓡 1) ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂volume ∧
      ∫ x in Ω, (‖mgradient (𝓡 1) ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂volume =
        (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Ω, ξ x * (x 0) ^ (-7 / 6 : ℝ) ∂volume := by
    intro ξ hξ
    have hL : ∫ x in Ω, inner ℝ (mgradient (𝓡 1) ξ x) (pGradientField (𝓡 1) p ρ x) *
          ρ x ^ (α + β) ∂volume =
        (1 / 6 : ℝ) ^ (1 / 2 : ℝ) * ∫ x in Ω, inner ℝ (gradient ξ x)
          (lastBasisVec 1 (le_refl 1)) * (x 0) ^ (-1 / 6 : ℝ) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hxpos : 0 < x 0 := (hmem x).mp hx
      rw [inner_tangentSpace_vectorSpace, mgradient_euclidean_eq_gradient,
        pGradientField_euclidean_eq]
      change inner ℝ (gradient ξ x) (‖gradient ρ x‖ ^ (p - 2) • gradient ρ x) *
          ρ x ^ (α + β) = _
      rw [hpGrad_eq x hx, real_inner_smul_right]
      have hr : ρ x ^ (α + β) = (x 0) ^ (1 / 4 : ℝ) := by
        simp only [ρ, α, β]; rw [← Real.rpow_mul hxpos.le]; norm_num
      rw [hr]
      have hadd : (x 0) ^ (-5 / 12 : ℝ) * (x 0) ^ (1 / 4 : ℝ) = (x 0) ^ (-1 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      calc ((1 / 6 : ℝ) ^ (1 / 2 : ℝ) * (x 0) ^ (-5 / 12 : ℝ)) *
              inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) *
              (x 0) ^ (1 / 4 : ℝ)
          = (1 / 6 : ℝ) ^ (1 / 2 : ℝ) *
              (inner ℝ (gradient ξ x) (lastBasisVec 1 (le_refl 1)) *
                ((x 0) ^ (-5 / 12 : ℝ) * (x 0) ^ (1 / 4 : ℝ))) := by ring
        _ = _ := by rw [hadd]
    have hR : ∫ x in Ω, (‖mgradient (𝓡 1) ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂volume =
        (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Ω, ξ x * (x 0) ^ (-7 / 6 : ℝ) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hxpos : 0 < x 0 := (hmem x).mp hx
      rw [hnorm_ρ x hx, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxpos.le _),
        ← Real.rpow_mul hxpos.le]
      simp only [ρ, p, α, β]
      rw [← Real.rpow_mul hxpos.le, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
      have hadd : (x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ)) * (x 0) ^ (-(1 / 6 : ℝ)) *
          (x 0) ^ ((1 / 6 : ℝ) * (0 + 3 / 2)) = (x 0) ^ (-7 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
      calc ((1 / 6 : ℝ) ^ (3 / 2 : ℝ) * (x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ))) *
              (x 0) ^ (-(1 / 6 : ℝ)) * (x 0) ^ ((1 / 6 : ℝ) * (0 + 3 / 2)) * ξ x
          = (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * (ξ x * ((x 0) ^ ((-5 / 6 : ℝ) * (3 / 2 : ℝ)) *
              (x 0) ^ (-(1 / 6 : ℝ)) * (x 0) ^ ((1 / 6 : ℝ) * (0 + 3 / 2)))) := by ring
        _ = _ := by rw [hadd]
    have h6 : (1 / 6 : ℝ) ^ (3 / 2 : ℝ) = (1 / 6 : ℝ) ^ (1 / 2 : ℝ) * (1 / 6 : ℝ) := by
      rw [← Real.rpow_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)]; norm_num
    rw [hL, hgreen1 (-1 / 6 : ℝ) ξ hξ, show (-1 / 6 : ℝ) - 1 = -7 / 6 by norm_num, hR, h6]
    exact ⟨by ring, rfl⟩
  have hprinted : PrintedWeakSubquadraticWeight (𝓡 1) Ω p α β ρ := by
    rw [printedWeakSubquadraticWeight_iff]
    intro ξ hξ hξ_nn
    rw [riemannianVolume_euclideanSpace]
    obtain ⟨h1, h2⟩ := hsub_id ξ hξ
    rw [h1, h2]
    have hnn : 0 ≤ (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Ω, ξ x * (x 0) ^ (-7 / 6 : ℝ) ∂volume :=
      mul_nonneg (by positivity) (setIntegral_nonneg hΩ.measurableSet fun x hx ↦
        mul_nonneg (hξ_nn x hx) (Real.rpow_nonneg ((hmem x).mp hx).le _))
    have hc : p - 1 + β = 2 := by simp only [p, β]; norm_num
    rw [hc]; linarith
  have hnot_repaired : ¬ WeakSubquadraticWeight (𝓡 1) Ω p α β ρ := by
    intro hrep
    rw [weakSubquadraticWeight_iff] at hrep
    let ξ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ hermiteBump 1 2 3 4 (x 0)
    have hξ : IsCc1On (𝓡 1) Ω ξ :=
      isCc1On_coord0_hermiteBump (by norm_num) (by norm_num) fun x hx ↦
        (hmem x).mpr (by linarith [hx.1])
    have hineq := hrep ξ hξ (fun x _ ↦ hermiteBump_nonneg 1 2 3 4 (x 0))
    rw [riemannianVolume_euclideanSpace] at hineq
    obtain ⟨h1, h2⟩ := hsub_id ξ hξ
    rw [h1, h2] at hineq
    have hint_pos : 0 < ∫ x in Ω, ξ x * (x 0) ^ (-7 / 6 : ℝ) ∂volume := by
      have hΩ_pre : Ω = equivFin1 ⁻¹' Ioi 0 := by ext x; simp [hmem]
      rw [hΩ_pre, setIntegral_euclidean1 (Ioi (0 : ℝ))
        (fun t : ℝ ↦ hermiteBump 1 2 3 4 t * t ^ (-7 / 6 : ℝ))]
      have hint : IntegrableOn (fun t : ℝ ↦ hermiteBump 1 2 3 4 t * t ^ (-7 / 6 : ℝ))
          (Ioi 0) volume := by
        have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
          (F := fun x : EuclideanSpace ℝ (Fin 1) ↦ ξ x * (x 0) ^ (-7 / 6 : ℝ)) hξ
          (fun x hx ↦ hξ.continuous.continuousAt.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.rpow_const
              (Or.inl ((hmem x).mp hx).ne')))
          (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
        rw [riemannianVolume_euclideanSpace, hΩ_pre] at hcc
        have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ξ x * (x 0) ^ (-7 / 6 : ℝ)) =
            (fun t : ℝ ↦ hermiteBump 1 2 3 4 t * t ^ (-7 / 6 : ℝ)) ∘ equivFin1 := by
          ext x; simp [ξ]
        rw [hcomp] at hcc
        exact (measurePreserving_equivFin1.integrableOn_comp_preimage
          (f := fun t : ℝ ↦ hermiteBump 1 2 3 4 t * t ^ (-7 / 6 : ℝ))
          equivFin1.measurableEmbedding).mp hcc
      have hsub_le : ∫ t in Icc (2 : ℝ) 3, (4 : ℝ) ^ (-7 / 6 : ℝ) ∂volume ≤
          ∫ t in Ioi (0 : ℝ), hermiteBump 1 2 3 4 t * t ^ (-7 / 6 : ℝ) ∂volume := by
        refine le_trans ?_ (setIntegral_mono_set hint
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦
            mul_nonneg (hermiteBump_nonneg 1 2 3 4 t) (Real.rpow_nonneg (le_of_lt ht) _)))
          (Eventually.of_forall fun t (ht : t ∈ Icc (2 : ℝ) 3) ↦ by
            change (0 : ℝ) < t; linarith [ht.1]))
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint.mono_set fun t ht ↦ by change (0 : ℝ) < t; linarith [ht.1])
          measurableSet_Icc fun t ht ↦ ?_
        rw [hermiteBump_eq_one (by norm_num) (by norm_num) ht.1 ht.2, one_mul]
        exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
      have hpos_c : 0 < ∫ t in Icc (2 : ℝ) 3, (4 : ℝ) ^ (-7 / 6 : ℝ) ∂volume := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num; positivity
      exact lt_of_lt_of_le hpos_c hsub_le
    have hIpos : 0 < (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * ∫ x in Ω, ξ x * (x 0) ^ (-7 / 6 : ℝ) ∂volume :=
      mul_pos (by positivity) hint_pos
    have hc : 1 / (p - 1 + β) = 1 / 2 := by simp only [p, β]; norm_num
    rw [hc] at hineq
    linarith
  exact ⟨⟨by norm_num, by norm_num⟩, hρ_pos, hsup, hprinted, hnot_repaired⟩

private lemma erratum2_sharp_hardy_constant :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := lastCoord 1 (le_refl 1)
    WeakSuperharmonicWeight (𝓡 1) Ω 2 0 0 ρ →
    IsSharpHardyConstant (𝓡 1) Ω 2 0 0 ρ := by
  dsimp only
  intro hsup
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := lastCoord 1 (le_refl 1)
  have hρ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ρ x = x 0 := fun x ↦ by
    simpa only [ρ, lastCoord_apply] using
      congrArg x.ofLp (Fin.ext rfl : (⟨1 - 1, by omega⟩ : Fin 1) = 0)
  have hΩ_pre : Ω = equivFin1 ⁻¹' Ioo 0 1 := by ext x; simp [Ω]
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by rw [hρ_eq x]; exact hx.1
  have hnm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖mgradient (𝓡 1) ρ y‖ = 1 :=
    fun y ↦ norm_mgradient_lastCoord 1 (le_refl 1) y
  rw [isSharpHardyConstant_iff]
  refine ⟨?_, ?_⟩
  · rw [hardyConstantValid_iff]
    intro u hu
    have h1 := theorem1_hardy_inequality_cc1 (I := 𝓡 1) hΩ (by norm_num)
      (contMDiff_iff_contDiff.mpr (contDiff_lastCoord 1 (le_refl 1))).contMDiffOn hρ_pos hsup hu
    have hcongr : ∫ x in Ω, (|u x| ^ (2 : ℝ) * ‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) /
          |ρ x| ^ (2 : ℝ)) * ρ x ^ (0 : ℝ)
          ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) =
        ∫ x in Ω, (|u x| ^ (2 : ℝ) * ‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) /
          ρ x ^ (2 : ℝ)) * ρ x ^ (0 : ℝ)
          ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by rw [abs_of_pos (hρ_pos x hx)]
    rw [hcongr]
    exact h1
  · intro K hK
    rw [hardyConstantValid_iff] at hK
    have hcoeff : hardyBestCoeff 2 0 = 1 / 4 := by rw [hardyBestCoeff_def]; norm_num
    rw [hcoeff]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := K - 1 / 4
    have hε : 0 < ε := sub_pos.mpr hgt
    let δ : ℝ := (1 / 4 : ℝ) * Real.exp (-(25 / ε))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 4 := by
      have h1 : Real.exp (-(25 / ε)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      change (1 / 4 : ℝ) * Real.exp (-(25 / ε)) < 1 / 4
      nlinarith
    let b : ℝ → ℝ := hermiteBump δ (2 * δ) (1 / 2) (3 / 4)
    let g : ℝ → ℝ := fun t ↦ b t * Real.sqrt t
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x 0)
    have hb_cc1 := isCc1On_coord0_hermiteBump (Ω := Ω) (a := δ) (b := 2 * δ) (c := 1 / 2)
      (d := 3 / 4) (by linarith) (by norm_num) fun x (hx : x 0 ∈ Icc δ (3 / 4)) ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hu_cc1 : IsCc1On (𝓡 1) Ω u := by
      rw [isCc1On_euclidean_iff] at hb_cc1 ⊢
      refine ⟨?_, hb_cc1.2.1.mul_right,
        (closure_minimal (s := Function.support u) (fun x hx ↦ subset_tsupport _
          (show b (x 0) ≠ 0 from fun h0 ↦ hx (by
            change b (x 0) * Real.sqrt (x 0) = 0; rw [h0, zero_mul])))
          (isClosed_tsupport _)).trans hb_cc1.2.2⟩
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Ω
      · have hsq_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (y 0)) x :=
          (Real.contDiffAt_sqrt hx.1.ne').comp x
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
        exact hb_cc1.1.contDiffAt.mul hsq_cd
      · have hnot : x ∉ tsupport (fun y : EuclideanSpace ℝ (Fin 1) ↦ b (y 0)) :=
          fun h ↦ hx (hb_cc1.2.2 h)
        have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
            simp [u, g, image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hineq := hK u hu_cc1
    rw [riemannianVolume_euclideanSpace] at hineq
    have hLHS_1d : ∫ x in Ω, (|u x| ^ (2 : ℝ) * ‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) /
          |ρ x| ^ (2 : ℝ)) * ρ x ^ (0 : ℝ) ∂volume =
        ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 / t ^ 2 ∂volume := by
      have h1 : ∫ x in Ω, (|u x| ^ (2 : ℝ) * ‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) /
            |ρ x| ^ (2 : ℝ)) * ρ x ^ (0 : ℝ) ∂volume =
          ∫ x in equivFin1 ⁻¹' Ioo (0 : ℝ) 1, (g (x 0)) ^ 2 / (x 0) ^ 2 ∂volume := by
        rw [← hΩ_pre]
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        rw [hnm x, Real.one_rpow, mul_one, Real.rpow_zero, mul_one,
          Real.rpow_two, sq_abs, Real.rpow_two, sq_abs, hρ_eq x]
      rw [h1, setIntegral_euclidean1 (Ioo (0 : ℝ) 1) (fun t ↦ (g t) ^ 2 / t ^ 2)]
    have hg_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t := fun t ht ↦
      ((contDiff_hermiteBump δ (2 * δ) (1 / 2) (3 / 4)).differentiable one_ne_zero t).mul
        (Real.hasDerivAt_sqrt ht.1.ne').differentiableAt
    have hdg_formula : ∀ t : ℝ, 0 < t →
        deriv g t = deriv b t * Real.sqrt t + b t * (1 / (2 * Real.sqrt t)) := fun t htpos ↦ by
      have hb_diff : DifferentiableAt ℝ b t :=
        (contDiff_hermiteBump δ (2 * δ) (1 / 2) (3 / 4)).differentiable one_ne_zero t
      have h1 : HasDerivAt g (deriv b t * Real.sqrt t + b t * (1 / (2 * Real.sqrt t))) t :=
        hb_diff.hasDerivAt.mul (Real.hasDerivAt_sqrt htpos.ne')
      exact h1.deriv
    have hRHS_1d : ∫ x in Ω, ‖mgradient (𝓡 1) u x‖ ^ (2 : ℝ) * ρ x ^ (0 : ℝ) ∂volume =
        ∫ t in Ioo (0 : ℝ) 1, (deriv g t) ^ 2 ∂volume := by
      have h1 : ∫ x in Ω, ‖mgradient (𝓡 1) u x‖ ^ (2 : ℝ) * ρ x ^ (0 : ℝ) ∂volume =
          ∫ x in equivFin1 ⁻¹' Ioo (0 : ℝ) 1, (deriv g (x 0)) ^ 2 ∂volume := by
        rw [← hΩ_pre]
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        rw [Real.rpow_zero, mul_one, norm_mgradient_euclidean,
          norm_gradient_comp_coord0 (hg_diff (x 0) hx), Real.rpow_two, sq_abs]
      rw [h1, setIntegral_euclidean1 (Ioo (0 : ℝ) 1) (fun t ↦ (deriv g t) ^ 2)]
    rw [hLHS_1d, hRHS_1d] at hineq
    have hL_int : IntegrableOn (fun t : ℝ ↦ (g t) ^ 2 / t ^ 2) (Ioo 0 1) volume := by
      have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x : EuclideanSpace ℝ (Fin 1) ↦ (u x) ^ 2 / (x 0) ^ 2) hu_cc1
        (fun x hx ↦ (hu_cc1.continuous.continuousAt.pow 2).div
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.pow 2)
          (sq_pos_of_pos hx.1).ne')
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      rw [riemannianVolume_euclideanSpace, hΩ_pre] at hcc
      have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (u x) ^ 2 / (x 0) ^ 2) =
          (fun t : ℝ ↦ (g t) ^ 2 / t ^ 2) ∘ equivFin1 := by ext x; simp [u]
      rw [hcomp] at hcc
      exact (measurePreserving_equivFin1.integrableOn_comp_preimage
        (f := fun t : ℝ ↦ (g t) ^ 2 / t ^ 2) equivFin1.measurableEmbedding).mp hcc
    have hlog : ∫ t in Ioc (2 * δ) (1 / 2 : ℝ), t⁻¹ ∂volume = 25 / ε := by
      rw [← intervalIntegral.integral_of_le (by linarith),
        integral_inv_of_pos (by linarith) (by norm_num)]
      have hdiv : (1 / 2 : ℝ) / (2 * δ) = Real.exp (25 / ε) := by
        dsimp only [δ]
        rw [Real.exp_neg]
        have hexp : Real.exp (25 / ε) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hexp]; ring
      rw [hdiv, Real.log_exp]
    have hL_ge : 25 / ε ≤ ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 / t ^ 2 ∂volume := by
      rw [← hlog]
      refine le_trans (le_of_eq ?_) (setIntegral_mono_set hL_int
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t _ ↦ by positivity))
        (Eventually.of_forall fun t (ht : t ∈ Ioc (2 * δ) (1 / 2)) ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have htpos : 0 < t := by linarith [ht.1]
      have hb1 : b t = 1 := hermiteBump_eq_one (by linarith) (by norm_num) ht.1.le ht.2
      simp only [g, hb1, one_mul, Real.sq_sqrt htpos.le]
      field_simp [htpos.ne']
    have hR_int : IntegrableOn (fun t : ℝ ↦ (deriv g t) ^ 2) (Ioo 0 1) volume := by
      have hu_cd := ((isCc1On_euclidean_iff Ω u).1 hu_cc1).1
      have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖gradient u x‖ ^ 2) hu_cc1
        (fun x _ ↦ ((hu_cd.continuous_gradient one_ne_zero).continuousAt.norm).pow 2)
        (fun x hx ↦ by
          have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            ((isClosed_tsupport u).isOpen_compl.mem_nhds hx) fun y hy ↦
            image_eq_zero_of_notMem_tsupport hy
          have h0g : gradient u x = 0 := by
            rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
          simp [h0g])
      rw [riemannianVolume_euclideanSpace] at hcc
      have hcongr : IntegrableOn ((fun t : ℝ ↦ (deriv g t) ^ 2) ∘ equivFin1)
          (equivFin1 ⁻¹' Ioo 0 1) volume := by
        rw [← hΩ_pre]
        refine hcc.congr_fun (fun x hx ↦ ?_) hΩ.measurableSet
        simp only [Function.comp_apply, equivFin1_apply]
        rw [norm_gradient_comp_coord0 (hg_diff (x 0) hx), sq_abs]
      exact (measurePreserving_equivFin1.integrableOn_comp_preimage
        (f := fun t : ℝ ↦ (deriv g t) ^ 2) equivFin1.measurableEmbedding).mp hcongr
    have hR_le : ∫ t in Ioo (0 : ℝ) 1, (deriv g t) ^ 2 ∂volume ≤ (1 / 4) * (25 / ε) + 23 := by
      have hI : IntegrableOn (fun t : ℝ ↦ (deriv g t) ^ 2) (Ioc 0 1) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hR_int
      have hsplit : ∫ t in Ioo (0 : ℝ) 1, (deriv g t) ^ 2 ∂volume =
          (∫ t in Ioc δ (2 * δ), (deriv g t) ^ 2 ∂volume) +
          (∫ t in Ioc (2 * δ) (1 / 2 : ℝ), (deriv g t) ^ 2 ∂volume) +
          (∫ t in Ioc (1 / 2 : ℝ) (3 / 4 : ℝ), (deriv g t) ^ 2 ∂volume) := by
        rw [(MeasureTheory.integral_Ioc_eq_integral_Ioo).symm]
        have hsub_int : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ 1 →
            IntervalIntegrable (fun t : ℝ ↦ (deriv g t) ^ 2) volume a c := fun a c ha hac hc ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
          exact hI.mono_set fun t ht ↦ ⟨lt_of_le_of_lt ha ht.1, le_trans ht.2 hc⟩
        rw [← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int 0 δ le_rfl hδ_pos.le (by linarith))
            (hsub_int δ 1 hδ_pos.le (by linarith) le_rfl),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int δ (2 * δ) hδ_pos.le (by linarith) (by linarith))
            (hsub_int (2 * δ) 1 (by linarith) (by linarith) le_rfl),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int (2 * δ) (1 / 2) (by linarith) (by linarith) (by norm_num))
            (hsub_int (1 / 2) 1 (by norm_num) (by norm_num) le_rfl),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num))
            (hsub_int (3 / 4) 1 (by norm_num) (by norm_num) le_rfl)]
        have hz1 : ∫ t in (0 : ℝ)..δ, (deriv g t) ^ 2 = 0 := by
          rw [intervalIntegral.integral_of_le hδ_pos.le]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          by_cases hlt : t < δ
          · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
                have hs' : s < δ := hs
                have hb0 : b s = 0 := hermiteBump_eq_zero_of_le (by linarith) hs'.le
                simp [g, hb0]
            rw [hev.deriv_eq, deriv_const]; norm_num
          · have hteq : t = δ := le_antisymm ht.2 (le_of_not_gt hlt)
            subst hteq
            have hev : b =ᶠ[𝓝 δ] fun s ↦ hermiteStep ((s - δ) / δ) :=
              Filter.eventually_of_mem (Iio_mem_nhds (show δ < 1 / 2 by linarith)) fun s hs ↦ by
                have hs' : s < 1 / 2 := hs
                have h2 : 1 ≤ (3 / 4 - s) / (3 / 4 - 1 / 2) :=
                  (one_le_div (by norm_num)).mpr (by linarith)
                simp only [b, hermiteBump_def, hermiteStep_of_one_le h2, mul_one,
                  show 2 * δ - δ = δ by ring]
            have hbd0 : deriv b δ = 0 := by
              rw [hev.deriv_eq]
              have hlin : HasDerivAt (fun s : ℝ ↦ (s - δ) / δ) (1 / δ) δ :=
                ((hasDerivAt_id δ).sub_const δ).div_const δ
              have hcomp : HasDerivAt (fun s : ℝ ↦ hermiteStep ((s - δ) / δ))
                  (6 * max 0 (min 1 ((δ - δ) / δ)) *
                    (1 - max 0 (min 1 ((δ - δ) / δ))) * (1 / δ)) δ :=
                (hasDerivAt_hermiteStep ((δ - δ) / δ)).comp (h := fun s : ℝ ↦ (s - δ) / δ) δ hlin
              rw [hcomp.deriv, sub_self, zero_div]; norm_num
            have hbδ : b δ = 0 := hermiteBump_eq_zero_of_le (by linarith) le_rfl
            rw [hdg_formula δ hδ_pos, hbd0, hbδ]; norm_num
        have hz2 : ∫ t in (3 / 4 : ℝ)..1, (deriv g t) ^ 2 = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by
              have hs' : 3 / 4 < s := hs
              have hb0 : b s = 0 := hermiteBump_eq_zero_of_ge (by norm_num) hs'.le
              simp [g, hb0]
          rw [hev.deriv_eq, deriv_const]; norm_num
        rw [hz1, hz2, zero_add, add_zero,
          intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by norm_num)]
        ring
      rw [hsplit]
      have hI1 : ∫ t in Ioc δ (2 * δ), (deriv g t) ^ 2 ∂volume ≤ 9 := by
        have hpt : ∀ t ∈ Ioc δ (2 * δ), (deriv g t) ^ 2 ≤ 9 / δ := fun t ht ↦ by
          have htpos : 0 < t := by linarith [ht.1]
          have hev : b =ᶠ[𝓝 t] fun s ↦ hermiteStep ((s - δ) / δ) :=
            Filter.eventually_of_mem (Iio_mem_nhds (show t < 1 / 2 by linarith [ht.2]))
              fun s hs ↦ by
                have hs' : s < 1 / 2 := hs
                have h2 : 1 ≤ (3 / 4 - s) / (3 / 4 - 1 / 2) :=
                  (one_le_div (by norm_num)).mpr (by linarith)
                simp only [b, hermiteBump_def, hermiteStep_of_one_le h2, mul_one,
                  show 2 * δ - δ = δ by ring]
          have hdb : |deriv b t| ≤ 3 / (2 * δ) := by
            have hlin : HasDerivAt (fun s : ℝ ↦ (s - δ) / δ) (1 / δ) t :=
              ((hasDerivAt_id t).sub_const δ).div_const δ
            have hcomp : HasDerivAt (fun s : ℝ ↦ hermiteStep ((s - δ) / δ))
                (deriv hermiteStep ((t - δ) / δ) * (1 / δ)) t := by
              have h2 := (hasDerivAt_hermiteStep ((t - δ) / δ)).comp t hlin
              rw [← (hasDerivAt_hermiteStep _).deriv] at h2
              exact h2
            rw [hev.deriv_eq, hcomp.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hδ_pos)]
            have hle := abs_deriv_hermiteStep_le ((t - δ) / δ)
            calc |deriv hermiteStep ((t - δ) / δ)| * (1 / δ)
                ≤ (3 / 2) * (1 / δ) := mul_le_mul_of_nonneg_right hle (by positivity)
              _ = 3 / (2 * δ) := by ring
          have hsq_hi : Real.sqrt t ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt ht.2
          have hsq_lo : Real.sqrt δ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1.le
          have habs : |deriv g t| ≤ 3 / Real.sqrt δ := by
            rw [hdg_formula t htpos]
            have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
            have h1 : |deriv b t * Real.sqrt t| ≤ (3 / (2 * δ)) * Real.sqrt (2 * δ) := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
              exact mul_le_mul hdb hsq_hi (Real.sqrt_nonneg _) (by positivity)
            have h2 : |b t * (1 / (2 * Real.sqrt t))| ≤ 1 / (2 * Real.sqrt δ) := by
              rw [abs_mul, abs_of_nonneg (hermiteBump_nonneg _ _ _ _ _),
                abs_of_nonneg (by positivity)]
              calc b t * (1 / (2 * Real.sqrt t))
                  ≤ 1 * (1 / (2 * Real.sqrt δ)) := mul_le_mul (hermiteBump_le_one _ _ _ _ _)
                      (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity)
                      zero_le_one
                _ = 1 / (2 * Real.sqrt δ) := one_mul _
            have hrt2 : Real.sqrt (2 * δ) ≤ 3 / 2 * Real.sqrt δ := by
              rw [Real.sqrt_mul two_pos.le]
              have : Real.sqrt 2 ≤ 3 / 2 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg δ]
            have hterm1 : (3 / (2 * δ)) * Real.sqrt (2 * δ) ≤ 9 / (4 * Real.sqrt δ) := by
              calc (3 / (2 * δ)) * Real.sqrt (2 * δ)
                  ≤ (3 / (2 * δ)) * (3 / 2 * Real.sqrt δ) :=
                    mul_le_mul_of_nonneg_left hrt2 (by positivity)
                _ = 9 / (4 * Real.sqrt δ) := by
                    field_simp [hsqδ.ne', hδ_pos.ne']
                    nlinarith [Real.mul_self_sqrt hδ_pos.le]
            calc |deriv b t * Real.sqrt t + b t * (1 / (2 * Real.sqrt t))|
                ≤ |deriv b t * Real.sqrt t| + |b t * (1 / (2 * Real.sqrt t))| := abs_add_le _ _
              _ ≤ 9 / (4 * Real.sqrt δ) + 1 / (2 * Real.sqrt δ) := by linarith
              _ ≤ 3 / Real.sqrt δ := by
                  field_simp [hsqδ.ne']; linarith
          calc (deriv g t) ^ 2 = |deriv g t| ^ 2 := (sq_abs _).symm
            _ ≤ (3 / Real.sqrt δ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (deriv g t)]) habs
            _ = 9 / δ := by rw [div_pow, Real.sq_sqrt hδ_pos.le]; norm_num
        have hsub := setIntegral_mono_on
          (hI.mono_set fun t (ht : t ∈ Ioc δ (2 * δ)) ↦ ⟨lt_trans hδ_pos ht.1, by linarith [ht.2]⟩)
          (integrableOn_const (by simp)) measurableSet_Ioc hpt
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)] at hsub
        calc ∫ t in Ioc δ (2 * δ), (deriv g t) ^ 2 ∂volume
            ≤ (2 * δ - δ) * (9 / δ) := by simpa only [smul_eq_mul] using hsub
          _ = 9 := by field_simp [hδ_pos.ne']; ring
      have hI2 : ∫ t in Ioc (2 * δ) (1 / 2 : ℝ), (deriv g t) ^ 2 ∂volume =
          (1 / 4) * (25 / ε) := by
        have heq : ∫ t in Ioc (2 * δ) (1 / 2 : ℝ), (deriv g t) ^ 2 ∂volume =
            (1 / 4 : ℝ) * ∫ t in Ioc (2 * δ) (1 / 2 : ℝ), t⁻¹ ∂volume := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          have htpos : 0 < t := by linarith [ht.1]
          by_cases hlt : t < 1 / 2
          · have hev : g =ᶠ[𝓝 t] Real.sqrt :=
              Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) fun s hs ↦ by
                have hb1 : b s = 1 :=
                  hermiteBump_eq_one (by linarith) (by norm_num) hs.1.le hs.2.le
                simp only [g, hb1, one_mul]
            rw [hev.deriv_eq, (Real.hasDerivAt_sqrt htpos.ne').deriv, div_pow, one_pow,
              mul_pow, Real.sq_sqrt htpos.le]
            field_simp [htpos.ne']; norm_num
          · have hteq : t = 1 / 2 := le_antisymm ht.2 (le_of_not_gt hlt)
            subst hteq
            have hev : b =ᶠ[𝓝 (1 / 2 : ℝ)]
                fun s ↦ hermiteStep ((3 / 4 - s) / (1 / 4 : ℝ)) :=
              Filter.eventually_of_mem (Ioi_mem_nhds (show 2 * δ < 1 / 2 by linarith))
                fun s hs ↦ by
                  have hs' : 2 * δ < s := hs
                  have h1 : 1 ≤ (s - δ) / (2 * δ - δ) :=
                    (one_le_div (by linarith)).mpr (by linarith)
                  simp only [b, hermiteBump_def, hermiteStep_of_one_le h1, one_mul,
                    show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num]
            have hdb0 : deriv b (1 / 2) = 0 := by
              rw [hev.deriv_eq]
              have hlin := ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (3 / 4 : ℝ)).div_const (1 / 4 : ℝ)
              have hcomp : HasDerivAt (fun s : ℝ ↦ hermiteStep ((3 / 4 - s) / (1 / 4 : ℝ)))
                  (6 * max 0 (min 1 (((3 / 4 : ℝ) - 1 / 2) / (1 / 4 : ℝ))) *
                    (1 - max 0 (min 1 (((3 / 4 : ℝ) - 1 / 2) / (1 / 4 : ℝ)))) *
                    (-1 / (1 / 4 : ℝ))) (1 / 2 : ℝ) :=
                (hasDerivAt_hermiteStep (((3 / 4 : ℝ) - 1 / 2) / (1 / 4 : ℝ))).comp (1 / 2 : ℝ) hlin
              rw [hcomp.deriv, show ((3 / 4 : ℝ) - 1 / 2) / (1 / 4 : ℝ) = 1 by norm_num]; norm_num
            have hb1 : b (1 / 2) = 1 :=
              hermiteBump_eq_one (by linarith) (by norm_num) (by linarith) le_rfl
            rw [hdg_formula (1 / 2) (by norm_num), hdb0, hb1, zero_mul, zero_add, one_mul,
              div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
        rw [heq, hlog]
      have hI3 : ∫ t in Ioc (1 / 2 : ℝ) (3 / 4 : ℝ), (deriv g t) ^ 2 ∂volume ≤ 14 := by
        have hpt : ∀ t ∈ Ioc (1 / 2 : ℝ) (3 / 4 : ℝ), (deriv g t) ^ 2 ≤ 56 := fun t ht ↦ by
          have htpos : 0 < t := by linarith [ht.1]
          have hev : b =ᶠ[𝓝 t] fun s ↦ hermiteStep ((3 / 4 - s) / (1 / 4 : ℝ)) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (show 2 * δ < t by linarith [ht.1]))
              fun s hs ↦ by
                have hs' : 2 * δ < s := hs
                have h1 : 1 ≤ (s - δ) / (2 * δ - δ) :=
                  (one_le_div (by linarith)).mpr (by linarith)
                simp only [b, hermiteBump_def, hermiteStep_of_one_le h1, one_mul,
                  show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num]
          have hdb : |deriv b t| ≤ 6 := by
            have hlin := ((hasDerivAt_id t).const_sub (3 / 4 : ℝ)).div_const (1 / 4 : ℝ)
            have hcomp : HasDerivAt (fun s : ℝ ↦ hermiteStep ((3 / 4 - s) / (1 / 4 : ℝ)))
                (deriv hermiteStep ((3 / 4 - t) / (1 / 4 : ℝ)) * (-1 / (1 / 4 : ℝ))) t := by
              have h2 := (hasDerivAt_hermiteStep ((3 / 4 - t) / (1 / 4 : ℝ))).comp t hlin
              rw [← (hasDerivAt_hermiteStep _).deriv] at h2
              exact h2
            rw [hev.deriv_eq, hcomp.deriv, abs_mul]
            have hle := abs_deriv_hermiteStep_le ((3 / 4 - t) / (1 / 4 : ℝ))
            have h4 : |(-1 : ℝ) / (1 / 4 : ℝ)| = 4 := by norm_num
            rw [h4]; linarith only [hle]
          have hsq_le1 : Real.sqrt t ≤ 1 := by
            rw [Real.sqrt_le_one]; linarith only [ht.2]
          have hsq_ge : 1 / 2 ≤ Real.sqrt t := by
            rw [Real.le_sqrt (by norm_num) htpos.le]; linarith only [ht.1]
          have habs : |deriv g t| ≤ 7 := by
            rw [hdg_formula t htpos]
            have h1 : |deriv b t * Real.sqrt t| ≤ 6 := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
              nlinarith [abs_nonneg (deriv b t), Real.sqrt_nonneg t, hdb, hsq_le1]
            have h2 : |b t * (1 / (2 * Real.sqrt t))| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg (hermiteBump_nonneg _ _ _ _ _),
                abs_of_nonneg (by positivity)]
              have hinv : 1 / (2 * Real.sqrt t) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith only [hsq_ge]
              nlinarith [hermiteBump_nonneg δ (2 * δ) (1 / 2) (3 / 4) t,
                hermiteBump_le_one δ (2 * δ) (1 / 2) (3 / 4) t, hinv]
            linarith only [abs_add_le (deriv b t * Real.sqrt t) (b t * (1 / (2 * Real.sqrt t))),
              h1, h2]
          calc (deriv g t) ^ 2 = |deriv g t| ^ 2 := (sq_abs _).symm
            _ ≤ 7 ^ 2 := sq_le_sq' (by linarith only [abs_nonneg (deriv g t), habs]) habs
            _ ≤ 56 := by norm_num
        have hsub := setIntegral_mono_on
          (hI.mono_set fun t (ht : t ∈ Ioc (1 / 2 : ℝ) (3 / 4 : ℝ)) ↦
            ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioc hpt
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hsub
        linarith only [hsub]
      linarith only [hI1, hI2, hI3]
    have hK_eq : K = 1 / 4 + ε := by dsimp only [ε]; ring
    have hK_mul : (1 / 4 + ε) * (25 / ε) ≤
        K * ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 / t ^ 2 ∂volume := by
      rw [← hK_eq]
      exact mul_le_mul_of_nonneg_left hL_ge (by linarith only [hgt])
    have hstrict : (1 / 4) * (25 / ε) + 23 < (1 / 4 + ε) * (25 / ε) := by
      have h25 : (1 / 4 + ε) * (25 / ε) = (1 / 4) * (25 / ε) + 25 := by field_simp [hε.ne']
      linarith only [h25]
    exact not_lt_of_ge ((hK_mul.trans hineq).trans hR_le) hstrict

/-- **Erratum 2** (`main.tex:230, 234`, Corollary 3 and Remark 4): on
`Ω = {x ∈ ℝ^1 | 0 < x_0 < 1}` with `p = 2`, `α = β = 0`, `ρ(x) = x_0`, the printed remainder
`V(x) = C * |∇ ρ(x)| / ρ(x)` with `C = C(2) / 2 > 0` admits the positive smooth subsolution
`φ(x) = 2 - x_0`, yet the Hardy constant `1/4` IS sharp on `Ω`. -/
theorem erratum2_corollary3_printed_V_disproof :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := lastCoord 1 (le_refl 1)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - x 0
    let C : ℝ := hardyConstantC 2 / 2
    let V_print : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ C * (‖mgradient (𝓡 1) ρ x‖ / ρ x)
    IsOpen Ω ∧
    0 < C ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧
    (∀ x ∈ Ω, 0 < φ x) ∧
    WeakSuperharmonicWeight (𝓡 1) Ω 2 0 0 ρ ∧
    WeakRemainderSubsolution (𝓡 1) Ω 2 0 0 ρ V_print φ ∧
    IsSharpHardyConstant (𝓡 1) Ω 2 0 0 ρ := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := lastCoord 1 (le_refl 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - x 0
  set C : ℝ := hardyConstantC 2 / 2
  let V_print : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ C * (‖mgradient (𝓡 1) ρ x‖ / ρ x)
  have hρ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ρ x = x 0 := fun x ↦ by
    simpa only [ρ, lastCoord_apply] using
      congrArg x.ofLp (Fin.ext rfl : (⟨1 - 1, by omega⟩ : Fin 1) = 0)
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hC_pos : 0 < C := div_pos (hardyConstantC_pos (by norm_num)) two_pos
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by rw [hρ_eq x]; exact hx.1
  have hφ_pos : ∀ x ∈ Ω, 0 < φ x := fun x hx ↦ by change 0 < 2 - x 0; linarith [hx.2]
  have hΩ_sub_H : Ω ⊆ halfSpace 1 (le_refl 1) := fun x hx ↦
    (mem_halfSpace_iff 1 (le_refl 1) x).mpr (hρ_pos x hx)
  have hsup : WeakSuperharmonicWeight (𝓡 1) Ω 2 0 0 ρ := by
    have hH := weakSuperharmonicWeight_halfSpace (N := 1) (le_refl 1) (p := 2) (α := 0) (β := 0)
      (by norm_num) (by norm_num)
    rw [weakSuperharmonicWeight_iff] at hH ⊢
    intro ξ hξ hξ_nn
    have hξH : IsCc1On (𝓡 1) (halfSpace 1 (le_refl 1)) ξ :=
      (isCc1On_iff _ _ _).mpr
        ⟨hξ.contMDiff, hξ.hasCompactSupport, hξ.tsupport_subset.trans hΩ_sub_H⟩
    have hnnH : ∀ x ∈ halfSpace 1 (le_refl 1), 0 ≤ ξ x := fun x _ ↦ by
      by_cases hx : x ∈ Ω
      · exact hξ_nn x hx
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hξ.tsupport_subset h))]
    have h1 := hH ξ hξH hnnH
    have heq1 : ∫ x in halfSpace 1 (le_refl 1), (‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) /
          ρ x ^ ((2 : ℝ) - 0)) * ξ x ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) =
        ∫ x in Ω, (‖mgradient (𝓡 1) ρ x‖ ^ (2 : ℝ) / ρ x ^ ((2 : ℝ) - 0)) * ξ x
          ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ω)
        (t := halfSpace 1 (le_refl 1)) (isOpen_halfSpace 1 (le_refl 1)).measurableSet hΩ_sub_H
        fun x hx ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hξ.tsupport_subset h)), mul_zero]
    have heq2 : ∫ x in halfSpace 1 (le_refl 1), inner ℝ (mgradient (𝓡 1) ξ x)
          (pGradientField (𝓡 1) 2 ρ x) * ρ x ^ (-(2 : ℝ) + 1 + 0)
          ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) =
        ∫ x in Ω, inner ℝ (mgradient (𝓡 1) ξ x) (pGradientField (𝓡 1) 2 ρ x) *
          ρ x ^ (-(2 : ℝ) + 1 + 0) ∂riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ω)
        (t := halfSpace 1 (le_refl 1)) (isOpen_halfSpace 1 (le_refl 1)).measurableSet hΩ_sub_H
        fun x hx ↦ ?_
      rw [mgradient_eq_zero_of_notMem_tsupport (𝓡 1) (fun h ↦ hx.2 (hξ.tsupport_subset h)),
        inner_zero_left, zero_mul]
    rw [heq1, heq2] at h1
    exact h1
  have hnm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖mgradient (𝓡 1) ρ y‖ = 1 :=
    fun y ↦ norm_mgradient_lastCoord 1 (le_refl 1) y
  have hode : WeakRemainderSubsolution (𝓡 1) Ω 2 0 0 ρ V_print φ := by
    have hφ_cd : ContDiff ℝ 1 φ :=
      contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have hgrad_φ : ∀ x, gradient φ x = (-1 : ℝ) • lastBasisVec 1 (le_refl 1) := fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1 : ℝ) (x 0) :=
        (hasDerivAt_id (x 0)).const_sub 2
      rw [gradient_comp_coord0 hd.differentiableAt, hd.deriv]
    have hn1 : ‖lastBasisVec 1 (le_refl 1)‖ = 1 := by
      rw [lastBasisVec_def]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    rw [weakRemainderSubsolution_iff]
    intro ξ hξ hξ_nn
    rw [riemannianVolume_euclideanSpace]
    let Z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (φ x)⁻¹ • ((-1 : ℝ) • lastBasisVec 1 (le_refl 1))
    have hZ_cd : ContDiffOn ℝ 1 Z Ω := fun x hx ↦
      ((hφ_cd.contDiffAt.inv (hφ_pos x hx).ne').smul contDiffAt_const).contDiffWithinAt
    have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
    have hdivZ : ∀ x ∈ Ω, divergence (𝓡 1) (fun y ↦ (Z y : TangentSpace (𝓡 1) y)) x =
        -((φ x) ^ (-2 : ℝ)) := fun x hx ↦ by
      have hφx : 0 < φ x := hφ_pos x hx
      have hd : HasDerivAt (fun t : ℝ ↦ (2 - t)⁻¹) ((2 - x 0) ^ (-2 : ℝ)) (x 0) := by
        have h1 := ((hasDerivAt_id (x 0)).const_sub (2 : ℝ)).inv hφx.ne'
        convert h1 using 1
        · ext t; simp
        · simp only [id_eq]; rw [Real.rpow_neg hφx.le, Real.rpow_two]; ring
      have hf_hfd := hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      have hfd := hf_hfd.smul_const ((-1 : ℝ) • lastBasisVec 1 (le_refl 1))
      have hfd' : HasFDerivAt Z
          (((φ x ^ (-2 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
            ((-1 : ℝ) • lastBasisVec 1 (le_refl 1))) x := hfd
      rw [divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin 1))
        hfd'.differentiableAt, hfd'.fderiv]
      let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, Fin.sum_univ_one]
      have hb0 : b 0 = lastBasisVec 1 (le_refl 1) := by
        simp [b, EuclideanSpace.basisFun_apply, lastBasisVec_def]
      rw [smul_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hb0, b.repr_self,
        Finsupp.single_eq_same, mul_one, hb0]
      have h1 : (lastBasisVec 1 (le_refl 1)) 0 = 1 := by
        have heq : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = lastBasisVec 1 (le_refl 1) := by
          rw [lastBasisVec_def]; congr 1
        have h2 : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            (lastBasisVec 1 (le_refl 1)) = 1 := by
          rw [heq, real_inner_self_eq_norm_sq, hn1, one_pow]
        simpa [EuclideanSpace.inner_single_left] using h2
      change (φ x ^ (-2 : ℝ) * (lastBasisVec 1 (le_refl 1)) 0) * (-1) = _
      rw [h1]; ring
    have ht1 : ∫ x in Ω, inner ℝ (pGradientField (𝓡 1) 2 φ x) (mgradient (𝓡 1) ξ x) *
          φ x ^ (-(2 : ℝ) + 1) * ρ x ^ (0 : ℝ) ∂volume =
        ∫ x in Ω, ξ x * φ x ^ (-2 : ℝ) ∂volume := by
      have hl : ∫ x in Ω, inner ℝ (pGradientField (𝓡 1) 2 φ x) (mgradient (𝓡 1) ξ x) *
            φ x ^ (-(2 : ℝ) + 1) * ρ x ^ (0 : ℝ) ∂volume =
          ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
          mgradient_euclidean_eq_gradient, real_inner_comm, hgrad_φ, sub_self, Real.rpow_zero,
          one_smul, Real.rpow_zero, mul_one, show (-(2 : ℝ) + 1 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
        change inner ℝ (gradient ξ x) ((-1 : ℝ) • lastBasisVec 1 (le_refl 1)) * (φ x)⁻¹ =
          inner ℝ (gradient ξ x) ((φ x)⁻¹ • ((-1 : ℝ) • lastBasisVec 1 (le_refl 1)))
        rw [mul_comm]; exact (real_inner_smul_right _ _ _).symm
      rw [hl, hgreen, ← integral_neg]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      rw [hdivZ x hx]; ring
    have ht2 : ((2 : ℝ) - 1) * ∫ x in Ω, ‖mgradient (𝓡 1) φ x‖ ^ (2 : ℝ) * ξ x *
          ρ x ^ (0 : ℝ) * φ x ^ (-2 : ℝ) ∂volume =
        ∫ x in Ω, ξ x * φ x ^ (-2 : ℝ) ∂volume := by
      norm_num
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [norm_mgradient_euclidean, hgrad_φ, norm_smul, Real.norm_eq_abs, abs_neg, abs_one,
        hn1, mul_one, one_pow, one_mul]
    have ht3 : ((2 : ℝ) - 1 + 0) * ∫ x in Ω, inner ℝ (pGradientField (𝓡 1) 2 φ x)
          (mgradient (𝓡 1) ρ x) * ξ x * φ x ^ (-(2 : ℝ) + 1) * ρ x ^ (-1 + (0 : ℝ)) ∂volume =
        -∫ x in Ω, ξ x * (φ x)⁻¹ * (x 0)⁻¹ ∂volume := by
      rw [show (2 : ℝ) - 1 + 0 = 1 by norm_num, one_mul, ← integral_neg]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
        mgradient_euclidean_eq_gradient, hgrad_φ, gradient_lastCoord_eq, sub_self, Real.rpow_zero,
        one_smul, show (-(2 : ℝ) + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, add_zero,
        Real.rpow_neg_one, hρ_eq x]
      change inner ℝ ((-1 : ℝ) • lastBasisVec 1 (le_refl 1)) (lastBasisVec 1 (le_refl 1)) *
        ξ x * (φ x)⁻¹ * (x 0)⁻¹ = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]; ring
    rw [ht1, ht2, ht3, sub_self, zero_sub, neg_neg]
    have hintL : IntegrableOn (fun x ↦ V_print x / hardyConstantC 2 * ξ x * ρ x ^ (0 : ℝ))
        Ω volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x ↦ V_print x / hardyConstantC 2 * ξ x * ρ x ^ (0 : ℝ)) hξ
        (fun x hx ↦ by
          have heq : (fun y ↦ V_print y / hardyConstantC 2 * ξ y * ρ y ^ (0 : ℝ)) =
              fun y ↦ (1 / 2 : ℝ) * (y 0)⁻¹ * ξ y := by
            ext y
            have hCne := hardyConstantC_ne_zero (p := 2) (by norm_num)
            simp only [V_print, C, hnm y, Real.rpow_zero, mul_one, hρ_eq y]
            field_simp [hCne]
          rw [heq]
          exact (continuousAt_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.inv₀ hx.1.ne')).mul
            hξ.continuous.continuousAt)
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      rwa [riemannianVolume_euclideanSpace] at h
    have hintR : IntegrableOn (fun x ↦ ξ x * (φ x)⁻¹ * (x 0)⁻¹) Ω volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x ↦ ξ x * (φ x)⁻¹ * (x 0)⁻¹) hξ
        (fun x hx ↦ (hξ.continuous.continuousAt.mul
          (hφ_cd.continuous.continuousAt.inv₀ (hφ_pos x hx).ne')).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.inv₀ hx.1.ne'))
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      rwa [riemannianVolume_euclideanSpace] at h
    refine setIntegral_mono_on hintL hintR hΩ.measurableSet fun x hx ↦ ?_
    have hCne := hardyConstantC_ne_zero (p := 2) (by norm_num)
    simp only [V_print, C, hnm x, Real.rpow_zero, mul_one, hρ_eq x]
    have h1 : hardyConstantC 2 / 2 * (1 / x 0) / hardyConstantC 2 * ξ x =
        (1 / 2 : ℝ) * (x 0)⁻¹ * ξ x := by field_simp [hCne]
    rw [h1]
    have hhalf_le : (1 / 2 : ℝ) ≤ (φ x)⁻¹ := by
      rw [one_div, inv_le_inv₀ two_pos (hφ_pos x hx)]
      change 2 - x 0 ≤ 2; linarith [hx.1]
    have hnn : 0 ≤ ξ x * (x 0)⁻¹ := mul_nonneg (hξ_nn x hx) (inv_nonneg.mpr hx.1.le)
    nlinarith
  exact ⟨hΩ, hC_pos, hρ_pos, hφ_pos, hsup, hode, erratum2_sharp_hardy_constant hsup⟩

end Papers.arxiv_2308_10303
