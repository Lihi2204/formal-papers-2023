module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2305_15659.TaylorCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sharpness-Aware Perturbation Step, Hessian Decomposition, and Trace Gradient

This module develops the one-step and multi-step deterministic guarantees, the empirical risk
Hessian decomposition, clean product-measure integration for `samStepMeasure` and `samMeasure`,
and the expected projected perturbation estimate for the Sharpness-Aware Perturbation algorithm
(`samStep`, `samIterate`).

## Main declarations

- `Papers.arxiv_2305_15659.samPerturbDir`,
  `Papers.arxiv_2305_15659.samPerturbDir_def`,
  `Papers.arxiv_2305_15659.samStep_of_le_eq_samPerturbDir`,
  `Papers.arxiv_2305_15659.inner_samPerturbDir_gradient_eq_zero`, and
  `Papers.arxiv_2305_15659.norm_samPerturbDir_le`: sharpness-aware perturbation direction,
  orthogonality to `∇f(x)`, and per-sample Lipschitz norm bound.
- `Papers.arxiv_2305_15659.empiricalRisk_hessian_decomp` and
  `Papers.arxiv_2305_15659.empiricalRisk_trace_hessian_eq_sum`: rank-one sample Hessian
  decomposition and empirical risk Hessian trace formula on `XStar`.
- `Papers.arxiv_2305_15659.integrable_samStepMeasure`,
  `Papers.arxiv_2305_15659.integral_samStepMeasure`,
  `Papers.arxiv_2305_15659.ae_snd_mem_rademacher_samStepMeasure`,
  `Papers.arxiv_2305_15659.ae_abs_snd_le_one_samStepMeasure`,
  `Papers.arxiv_2305_15659.ae_snd_mem_rademacher_samMeasure`, and
  `Papers.arxiv_2305_15659.ae_abs_snd_le_one_samMeasure`: Bochner integrability, finite-sum
  expectation formula, and Rademacher almost-everywhere sign properties.
- `Papers.arxiv_2305_15659.norm_gradient_and_dist_le_of_samBasin`,
  `Papers.arxiv_2305_15659.samStep_stay_near_of_basin`, and
  `Papers.arxiv_2305_15659.samIterate_stay_near`: sublevel-set, gradient-norm, and
  distance-to-minima invariance along Sharpness-Aware Perturbation trajectories.
- `Papers.arxiv_2305_15659.norm_unitGrad_p_sub_le` and
  `Papers.arxiv_2305_15659.sam_trace_gradient_expectation`: mean-value unit-gradient bound and
  expected projected sharpness-aware perturbation identity with ambient-dimension factor `d`.

## Source correspondence

- Sharpness-aware perturbation step and trajectory well-definedness: `main_ICML.tex`
  (Section 4, lines 583--635, `arXiv:2305.15659v1`).
- Perturbation norm bound and iterate neighborhood invariance: `main_ICML.tex` (Appendix C,
  lines 1029--1051,
  `arXiv:2305.15659v1`).
- Empirical risk Hessian decomposition and expected projected perturbation:
  `main_ICML.tex` (Appendix C, lines 1055--1065, and Appendix D.6, lines 1327--1375,
  `arXiv:2305.15659v1`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section PerturbationDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sharpness-aware perturbation direction
`Proj_{∇f(x)}^⊥ ∇fᵢ(x + ρ σ ∇fᵢ(x) / ‖∇fᵢ(x)‖)` used in each small-gradient step of
`Algorithm 2`. -/
@[expose] def samPerturbDir {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (ρ : ℝ) (x : E)
    (sample : Fin n × ℝ) : E :=
  projPerp (gradient f x)
    (gradient (fi sample.1)
      (x + (ρ * sample.2) • ((‖gradient (fi sample.1) x‖⁻¹) • gradient (fi sample.1) x)))

/-- Unfolding lemma for `samPerturbDir`. -/
theorem samPerturbDir_def {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (ρ : ℝ) (x : E)
    (sample : Fin n × ℝ) :
    samPerturbDir f fi ρ x sample =
      projPerp (gradient f x)
        (gradient (fi sample.1)
          (x + (ρ * sample.2) • ((‖gradient (fi sample.1) x‖⁻¹) • gradient (fi sample.1) x))) :=
  rfl

/-- In the small-gradient regime `‖∇f(x)‖ ≤ eps0`, `samStep` steps along
`∇f(x) + samPerturbDir f fi ρ x sample`. -/
theorem samStep_of_le_eq_samPerturbDir {n : ℕ} {f : E → ℝ} {fi : Fin n → E → ℝ}
    {η η' ρ eps0 : ℝ} {x : E} (hx : ‖gradient f x‖ ≤ eps0) (sample : Fin n × ℝ) :
    samStep f fi η η' ρ eps0 x sample =
      x - η • (gradient f x + samPerturbDir f fi ρ x sample) := by
  rw [samStep_of_le hx, samPerturbDir_def]

/-- `samPerturbDir` is orthogonal to `∇f(x)`. -/
theorem inner_samPerturbDir_gradient_eq_zero {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ)
    (ρ : ℝ) (x : E) (sample : Fin n × ℝ) :
    ⟪samPerturbDir f fi ρ x sample, gradient f x⟫ = 0 :=
  inner_projPerp_right _ _

/-- Norm bound `‖samPerturbDir f fi ρ x sample‖ ≤ ‖∇fᵢ(x)‖ + βᵢ ρ` when `0 ≤ ρ`, `|σ| ≤ 1`,
and the `ρ`-ball around `x` lies inside `Metric.thickening ζ XStar`. -/
theorem norm_samPerturbDir_le
    {n : ℕ} {f : E → ℝ} {fi : Fin n → E → ℝ} {Φ : E → E} {XStar : Set E} {ζ ρ : ℝ}
    {sample : Fin n × ℝ} (sbi : SmoothnessBounds (fi sample.1) Φ XStar ζ)
    {x : E} (hρ : 0 ≤ ρ) (hσ : |sample.2| ≤ 1)
    (hball : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar) :
    ‖samPerturbDir f fi ρ x sample‖ ≤ ‖gradient (fi sample.1) x‖ + sbi.beta * ρ := by
  let gi := gradient (fi sample.1) x
  let dir := (‖gi‖⁻¹) • gi
  let y := x + (ρ * sample.2) • dir
  have hdir_le : ‖dir‖ ≤ 1 := by
    dsimp only [dir]
    by_cases hgi : gi = 0
    · simp [hgi]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg gi)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgi)]
  have hstep_le : ‖(ρ * sample.2) • dir‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
    calc
      ρ * |sample.2| * ‖dir‖ ≤ ρ * 1 * 1 := by gcongr
      _ = ρ := by ring
  have hx_mem : x ∈ Metric.thickening ζ XStar := hball (Metric.mem_closedBall_self hρ)
  have hy_mem : y ∈ Metric.thickening ζ XStar := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [y] using hstep_le
  calc
    ‖samPerturbDir f fi ρ x sample‖
        ≤ ‖gradient (fi sample.1) y‖ := norm_projPerp_le _ _
    _ = ‖gi + (gradient (fi sample.1) y - gi)‖ := by rw [add_sub_cancel]
    _ ≤ ‖gi‖ + ‖gradient (fi sample.1) y - gi‖ := norm_add_le _ _
    _ ≤ ‖gi‖ + sbi.beta * ‖y - x‖ := by
      gcongr
      exact sbi.lipschitz_gradient y hy_mem x hx_mem
    _ = ‖gi‖ + sbi.beta * ‖(ρ * sample.2) • dir‖ := by simp [y]
    _ ≤ ‖gi‖ + sbi.beta * ρ := by
      gcongr
      exact sbi.beta_pos.le

end PerturbationDirection

section EmpiricalRiskHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_fi_eq_deriv_smul
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {XStar : Set E}
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    {i : Fin n} {z : E}
    (hp : DifferentiableAt ℝ (p i) z)
    (hell : DifferentiableAt ℝ (fun w ↦ ell w (y i)) (p i z)) :
    gradient (fi i) z = deriv (fun w ↦ ell w (y i)) (p i z) • gradient (p i) z := by
  have hfeq : fi i = (fun w ↦ ell w (y i)) ∘ (p i) := funext (her.fi_eq i)
  have hcomp : HasFDerivAt (fi i) (deriv (fun w ↦ ell w (y i)) (p i z) • fderiv ℝ (p i) z) z := by
    rw [hfeq]
    exact hell.hasDerivAt.comp_hasFDerivAt z hp.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hcomp.fderiv, smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real, inner_gradient_left]

private lemma gradient_fi_eq_zero_of_mem_xStar
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {XStar : Set E}
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    {i : Fin n} {xStar : E} (hxStar : xStar ∈ XStar) :
    gradient (fi i) xStar = 0 := by
  have hx' : xStar ∈ {x : E | ∀ j : Fin n, p j x = y j} := her.xStar_eq ▸ hxStar
  have hpy : p i xStar = y i := hx' i
  have hmin : IsLocalMin (fi i) xStar := by
    filter_upwards with z
    rw [her.fi_eq i z, her.fi_eq i xStar, hpy]
    exact her.ell_min (y i) (p i z)
  have hf0 : fderiv ℝ (fi i) xStar = 0 := hmin.fderiv_eq_zero
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hf0, zero_apply, inner_zero_left]

/-- Rank-one sample Hessian decomposition and weighted-sum empirical risk Hessian decomposition
at any interpolating minimum `xStar ∈ XStar`:
`∇²fᵢ(x⋆) = n λᵢ(x⋆) uᵢ(x⋆) uᵢ(x⋆)^⊤` and `∇²f(x⋆) = ∑ᵢ λᵢ(x⋆) uᵢ(x⋆) uᵢ(x⋆)^⊤`. -/
theorem empiricalRisk_hessian_decomp
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {XStar : Set E}
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (hp : ∀ i : Fin n, ContDiffAt ℝ 2 (p i) xStar)
    (hell : ∀ i : Fin n, ContDiffAt ℝ 2 (fun z ↦ ell z (y i)) (y i)) :
    let u_i : Fin n → E := fun i ↦ (‖gradient (p i) xStar‖⁻¹) • gradient (p i) xStar
    let lam_i : Fin n → ℝ := fun i ↦
      (1 / (n : ℝ)) * deriv (deriv (fun z ↦ ell z (y i))) (y i) * ‖gradient (p i) xStar‖ ^ 2
    (∀ (i : Fin n) (v : E),
      TauCeti.hessianOperator (fi i) xStar v =
        ((n : ℝ) * lam_i i * ⟪u_i i, v⟫) • u_i i) ∧
    (∀ v : E,
      TauCeti.hessianOperator f xStar v =
        ∑ i : Fin n, (lam_i i * ⟪u_i i, v⟫) • u_i i) := by
  intro u_i lam_i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr her.n_pos.ne'
  have hx' : xStar ∈ {x : E | ∀ j : Fin n, p j x = y j} := her.xStar_eq ▸ hxStar
  have hfi_hess : ∀ (i : Fin n) (v : E),
      TauCeti.hessianOperator (fi i) xStar v =
        ((n : ℝ) * lam_i i * ⟪u_i i, v⟫) • u_i i := by
    intro i v
    let g : ℝ → ℝ := fun z ↦ ell z (y i)
    have hpy : p i xStar = y i := hx' i
    have hp_ev : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ (p i) z := by
      filter_upwards [(hp i).eventually (by simp)] with z hz
      exact hz.differentiableAt (by decide)
    have hell_ev_y : ∀ᶠ w in 𝓝 (p i xStar), DifferentiableAt ℝ g w := by
      rw [hpy]
      filter_upwards [(hell i).eventually (by simp)] with w hw
      exact hw.differentiableAt (by decide)
    have hp_cont : ContinuousAt (p i) xStar := (hp i).continuousAt
    have hell_ev : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ g (p i z) :=
      hp_cont.eventually hell_ev_y
    have hgrad_eq : gradient (fi i) =ᶠ[𝓝 xStar]
        fun z ↦ deriv g (p i z) • gradient (p i) z := by
      filter_upwards [hp_ev, hell_ev] with z h1 h2
      exact gradient_fi_eq_deriv_smul her h1 h2
    have hd_ell1 : HasDerivAt (deriv g) (deriv (deriv g) (y i)) (p i xStar) := by
      rw [hpy]
      have hc1 : ContDiffAt ℝ 1 (deriv g) (y i) :=
        ((hell i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact (hc1.differentiableAt one_ne_zero).hasDerivAt
    have hd_coef : HasFDerivAt (fun z ↦ deriv g (p i z))
        (deriv (deriv g) (y i) • fderiv ℝ (p i) xStar) xStar :=
      hd_ell1.comp_hasFDerivAt xStar ((hp i).differentiableAt (by decide)).hasFDerivAt
    have hd_gradp : HasFDerivAt (gradient (p i))
        (TauCeti.hessianOperator (p i) xStar) xStar :=
      (hp i).hasFDerivAt_gradient
    have hd_prod := hd_coef.smul hd_gradp
    have hd_fi : HasFDerivAt (gradient (fi i)) _ xStar :=
      hd_prod.congr_of_eventuallyEq hgrad_eq
    rw [← TauCeti.fderiv_gradient, hd_fi.fderiv]
    have hg0 : deriv g (p i xStar) = 0 := by
      rw [hpy]
      exact her.ell_deriv_eq_zero (y i)
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, hg0, zero_smul,
      zero_add, ← inner_gradient_left, smul_eq_mul]
    have hgp_ne : ‖gradient (p i) xStar‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (her.gradient_p_ne_zero xStar hxStar i)
    dsimp only [u_i, lam_i, g]
    rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
    congr 1
    field_simp [hn_ne, hgp_ne]
  refine ⟨hfi_hess, fun v ↦ ?_⟩
  have hfi_c2 : ∀ i : Fin n, ContDiffAt ℝ 2 (fi i) xStar := fun i ↦ by
    let g : ℝ → ℝ := fun z ↦ ell z (y i)
    have hpy : p i xStar = y i := hx' i
    have hg_c2 : ContDiffAt ℝ 2 g (p i xStar) := hpy.symm ▸ hell i
    have hfeq : fi i = g ∘ p i := funext (her.fi_eq i)
    rw [hfeq]
    exact hg_c2.comp xStar (hp i)
  have hf_grad_ev : gradient f =ᶠ[𝓝 xStar]
      fun z ↦ (1 / (n : ℝ)) • ∑ i : Fin n, gradient (fi i) z := by
    have hall : ∀ᶠ z in 𝓝 xStar, ∀ i : Fin n, DifferentiableAt ℝ (fi i) z := by
      rw [eventually_all]
      intro i
      filter_upwards [(hfi_c2 i).eventually (by simp)] with z hz
      exact hz.differentiableAt (by decide)
    filter_upwards [hall] with z hz
    have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, fi i w)
        (∑ i : Fin n, fderiv ℝ (fi i) z) z :=
      HasFDerivAt.fun_sum fun i _ ↦ (hz i).hasFDerivAt
    have hf_d : HasFDerivAt f ((1 / (n : ℝ)) • ∑ i : Fin n, fderiv ℝ (fi i) z) z := by
      rw [funext her.f_eq]
      simpa using hsum.const_mul (1 / (n : ℝ))
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, hf_d.fderiv, smul_apply, sum_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (inner_gradient_left).symm
  have hsum_hess : HasFDerivAt (fun z ↦ ∑ i : Fin n, gradient (fi i) z)
      (∑ i : Fin n, TauCeti.hessianOperator (fi i) xStar) xStar :=
    HasFDerivAt.fun_sum fun i _ ↦ (hfi_c2 i).hasFDerivAt_gradient
  have hf_hess : HasFDerivAt (gradient f)
      ((1 / (n : ℝ)) • ∑ i : Fin n, TauCeti.hessianOperator (fi i) xStar) xStar :=
    (hsum_hess.const_smul (1 / (n : ℝ))).congr_of_eventuallyEq hf_grad_ev
  rw [← TauCeti.fderiv_gradient, hf_hess.fderiv, smul_apply, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfi_hess i v, smul_smul]
  congr 1
  field_simp [hn_ne]

/-- Trace of the empirical risk Hessian on `XStar` equals `∑ᵢ λᵢ(x⋆)`. -/
theorem empiricalRisk_trace_hessian_eq_sum [FiniteDimensional ℝ E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {XStar : Set E}
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (hp : ∀ i : Fin n, ContDiffAt ℝ 2 (p i) xStar)
    (hell : ∀ i : Fin n, ContDiffAt ℝ 2 (fun z ↦ ell z (y i)) (y i)) :
    let lam_i : Fin n → ℝ := fun i ↦
      (1 / (n : ℝ)) * deriv (deriv (fun z ↦ ell z (y i))) (y i) * ‖gradient (p i) xStar‖ ^ 2
    LinearMap.trace ℝ E (TauCeti.hessianOperator f xStar).toLinearMap =
      ∑ i : Fin n, lam_i i := by
  intro lam_i
  classical
  let u_i : Fin n → E := fun i ↦ (‖gradient (p i) xStar‖⁻¹) • gradient (p i) xStar
  have hdecomp : ∀ v : E, TauCeti.hessianOperator f xStar v =
      ∑ i : Fin n, (lam_i i * ⟪u_i i, v⟫) • u_i i :=
    (empiricalRisk_hessian_decomp her hxStar hp hell).2
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (TauCeti.hessianOperator f xStar).toLinearMap,
    Matrix.trace]
  have hdiag : ∀ j, (LinearMap.toMatrix b.toBasis b.toBasis
      (TauCeti.hessianOperator f xStar).toLinearMap).diag j =
      ⟪b j, TauCeti.hessianOperator f xStar (b j)⟫ := fun j ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply]
    rfl
  simp_rw [hdiag, hdecomp, inner_sum, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu_norm : ‖u_i i‖ = 1 := by
    have hgp_ne : ‖gradient (p i) xStar‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (her.gradient_p_ne_zero xStar hxStar i)
    dsimp only [u_i]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgp_ne]
  have hsum_eq : (∑ j, lam_i i * ⟪u_i i, b j⟫ * ⟪b j, u_i i⟫) =
      lam_i i * ∑ j, ⟪b j, u_i i⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (u_i i) (b j)]
    ring
  rw [hsum_eq, b.sum_sq_inner_right, hu_norm, one_pow, mul_one]

end EmpiricalRiskHessian

section SAMStepMeasure

private lemma measurableEmbedding_prod_mk_left {n : ℕ} (c : ℝ) :
    MeasurableEmbedding (fun i : Fin n ↦ (i, c)) :=
  ⟨Prod.mk_left_injective c, measurable_id.prodMk measurable_const, fun s _ ↦ by
    have heq : (fun i : Fin n ↦ (i, c)) '' s = s ×ˢ {c} := by
      ext ⟨i, r⟩; simp [eq_comm]
    rw [heq]
    exact (MeasurableSet.of_discrete (s := s)).prod (measurableSet_singleton c)⟩

/-- Every function `Fin n × ℝ → F` into a normed group is Bochner integrable with respect to
`samStepMeasure n`, because `samStepMeasure n` is finitely supported on `Finset.univ ×ˢ {-1, 1}`. -/
theorem integrable_samStepMeasure {F : Type*} [NormedAddCommGroup F]
    (n : ℕ) (g : Fin n × ℝ → F) :
    Integrable g (samStepMeasure n) := by
  have hcomp : ∀ c : ℝ,
      Integrable g ((Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
        (Measure.dirac c)) := fun c ↦ by
    rw [Measure.prod_dirac c, (measurableEmbedding_prod_mk_left c).integrable_map_iff,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.integrable_uniformOn_finset Finset.univ (fun i ↦ g (i, c))
  rw [samStepMeasure_def, TauCeti.Probability.rademacherMeasure_eq, Measure.prod_add,
    Measure.prod_smul_right, Measure.prod_smul_right]
  exact ((hcomp (-1)).smul_measure ENNReal.coe_ne_top).add_measure
    ((hcomp 1).smul_measure ENNReal.coe_ne_top)

/-- Bochner expectation formula for `samStepMeasure n = Unif(Fin n) × Rademacher`. -/
theorem integral_samStepMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (n : ℕ) (g : Fin n × ℝ → F) :
    ∫ s, g s ∂samStepMeasure n =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ((1 / 2 : ℝ) • g (i, -1) + (1 / 2 : ℝ) • g (i, 1)) := by
  have hint : Integrable g (samStepMeasure n) := integrable_samStepMeasure n g
  rw [samStepMeasure_def] at hint ⊢
  rw [integral_prod g hint]
  simp_rw [TauCeti.Probability.integral_rademacherMeasure]
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  simp

/-- Almost surely under `samStepMeasure n`, the Rademacher sign coordinate equals `1` or `-1`. -/
theorem ae_snd_mem_rademacher_samStepMeasure (n : ℕ) :
    ∀ᵐ s ∂samStepMeasure n, s.2 = 1 ∨ s.2 = -1 := by
  have hr : ∀ᵐ r ∂TauCeti.Probability.rademacherMeasure, r = 1 ∨ r = -1 := by
    simpa [Measure.map_id] using
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id : TauCeti.Probability.rademacherMeasure.map id =
          TauCeti.Probability.rademacherMeasure)
  have hmeas : MeasurableSet {s : Fin n × ℝ | s.2 = 1 ∨ s.2 = -1} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).preimage measurable_snd
  rw [samStepMeasure_def, Measure.ae_prod_iff_ae_ae hmeas]
  exact Filter.Eventually.of_forall fun _ ↦ hr

/-- Almost surely under `samStepMeasure n`, the Rademacher sign coordinate satisfies `|s.2| ≤ 1`. -/
theorem ae_abs_snd_le_one_samStepMeasure (n : ℕ) :
    ∀ᵐ s ∂samStepMeasure n, |s.2| ≤ 1 := by
  filter_upwards [ae_snd_mem_rademacher_samStepMeasure n] with s hs
  rcases hs with h1 | h1 <;> simp [h1]

/-- Almost surely under `samMeasure n T`, every step sign coordinate `(ω.1 t).2` equals `1` or
`-1`. -/
theorem ae_snd_mem_rademacher_samMeasure (n T : ℕ) :
    ∀ᵐ ω ∂samMeasure n T, ∀ t : Fin T, (ω.1 t).2 = 1 ∨ (ω.1 t).2 = -1 := by
  have : IsFiniteMeasure (samStepMeasure n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isFiniteMeasureOfIsEmpty
    · have : NeZero n := ⟨hn.ne'⟩; infer_instance
  rw [samMeasure_def, ae_all_iff]
  intro t
  have hmeas : MeasurableSet {ω : SAMSampleSpace n T | (ω.1 t).2 = 1 ∨ (ω.1 t).2 = -1} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).preimage
      (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst))
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  have hpi : ∀ᵐ ω₁ ∂Measure.pi (fun _ : Fin T ↦ samStepMeasure n),
      (ω₁ t).2 = 1 ∨ (ω₁ t).2 = -1 := by
    have hstep : ∀ᵐ ω₁ ∂Measure.pi (fun _ : Fin T ↦ samStepMeasure n),
        ∀ j : Fin T, (ω₁ j).2 = 1 ∨ (ω₁ j).2 = -1 :=
      Filter.Eventually.filter_mono Measure.ae_pi_le_pi
        (Filter.eventually_pi fun _ ↦ ae_snd_mem_rademacher_samStepMeasure n)
    filter_upwards [hstep] with ω₁ hω₁
    exact hω₁ t
  exact hpi.mono fun ω₁ hω₁ ↦ Filter.Eventually.of_forall fun _ ↦ hω₁

/-- Almost surely under `samMeasure n T`, every step sign coordinate satisfies `|(ω.1 t).2| ≤ 1`. -/
theorem ae_abs_snd_le_one_samMeasure (n T : ℕ) :
    ∀ᵐ ω ∂samMeasure n T, ∀ t : Fin T, |(ω.1 t).2| ≤ 1 := by
  filter_upwards [ae_snd_mem_rademacher_samMeasure n T] with ω hω t
  rcases hω t with h1 | h1 <;> simp [h1]

end SAMStepMeasure

section StayNear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma segment_subset_thickening_of_ball {XStar : Set E} {ζ : ℝ} {c x y : E}
    (hc : c ∈ XStar) (hx : ‖x - c‖ < ζ) (hy : ‖y - c‖ < ζ) :
    segment ℝ x y ⊆ Metric.thickening ζ XStar :=
  ((convex_ball c ζ).segment_subset (by simpa only [mem_ball, dist_eq_norm] using hx)
    (by simpa only [mem_ball, dist_eq_norm] using hy)).trans (Metric.ball_subset_thickening hc ζ)

private lemma stay_near_of_norm_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x v : E} {η Mv : ℝ}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (horth : ⟪v, gradient f x⟫ = 0)
    (hv_le : ‖v‖ ≤ Mv)
    (hsublevel : f x - f (Φ x) ≤ (2 * sb.beta / α) * η * Mv ^ 2)
    (hseg : segment ℝ x (x - η • (gradient f x + v)) ⊆ Metric.thickening ζ XStar) :
    let xPlus := x - η • (gradient f x + v)
    xPlus ∈ Metric.thickening ζ XStar ∧
    f xPlus - f (Φ xPlus) ≤ (2 * sb.beta / α) * η * Mv ^ 2 := by
  intro xPlus
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x xPlus)
  have hPhi_eq : f (Φ xPlus) = f (Φ x) := f_Phi_eq_of_segment_mem hnb hseg
  have hdesc := perturbed_descent_step hnb sb hη_pos hη_beta horth hseg
  have hv_sq : ‖v‖ ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  refine ⟨hseg (right_mem_segment ℝ x xPlus), ?_⟩
  rw [hPhi_eq]
  by_cases hcase : ‖gradient f x‖ ^ 2 ≤ 2 * sb.beta * η * Mv ^ 2
  · have hpl_x : f x - f (Φ x) ≤ (sb.beta / α) * η * Mv ^ 2 := by
      calc
        f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := hnb.local_pl x hx
        _ ≤ (1 / (2 * α)) * (2 * sb.beta * η * Mv ^ 2) :=
          mul_le_mul_of_nonneg_left hcase (by positivity)
        _ = (sb.beta / α) * η * Mv ^ 2 := by field_simp [hα_pos.ne']
    have hη_mul : η * α ≤ 2 := (le_div_iff₀ hα_pos).mp hη_alpha
    have hcoeff : sb.beta * η ^ 2 / 2 ≤ (sb.beta / α) * η := by
      rw [div_le_iff₀ two_pos, show (sb.beta / α) * η * 2 = (sb.beta * η * 2) / α by ring,
        le_div_iff₀ hα_pos]
      nlinarith [mul_le_mul_of_nonneg_left hη_mul (mul_pos hβ_pos hη_pos).le]
    have hextra : (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 ≤ (sb.beta / α) * η * Mv ^ 2 :=
      (mul_le_mul_of_nonneg_left hv_sq (by positivity)).trans
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg Mv))
    have hnn_grad : 0 ≤ (1 / 2) * η * ‖gradient f x‖ ^ 2 := by positivity
    have htwo : 2 * (sb.beta / α * η * Mv ^ 2) = 2 * sb.beta / α * η * Mv ^ 2 := by ring
    dsimp only [xPlus]; linarith
  · push Not at hcase
    have h1 : (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 ≤ (sb.beta * η ^ 2 / 2) * Mv ^ 2 :=
      mul_le_mul_of_nonneg_left hv_sq (by positivity)
    have h2 : (sb.beta * η ^ 2 / 2) * Mv ^ 2 ≤ (1 / 2) * η * ‖gradient f x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcase.le (by positivity : 0 ≤ (1 / 2) * η)
      linarith [(by ring : (1 / 2) * η * (2 * sb.beta * η * Mv ^ 2) = (sb.beta * η ^ 2) * Mv ^ 2),
        (by positivity : 0 ≤ (sb.beta * η ^ 2 / 2) * Mv ^ 2)]
    dsimp only [xPlus]; linarith

private lemma rpow_half_mul_sq {b c : ℝ} (hc : 0 ≤ c) (h : b = 3 / 2 ∨ b = 5 / 2) :
    (c ^ b) ^ 2 = c ^ (if b = 3 / 2 then 3 else 5) := by
  rw [← Real.rpow_natCast (c ^ b) 2, ← Real.rpow_mul hc]
  rcases h with rfl | rfl <;> norm_num

/-- Inside `Metric.thickening ζ XStar`, the invariant basin bound
`f z - f (Φ z) ≤ (8 * β ^ 3 / α) * η * ρ ^ 2` implies `‖∇f(z)‖ ≤ eps0`,
`‖z - Φ z‖ ≤ (1 / α) * eps0`, and `‖z - Φ z‖ ≤ ρ` under the step-size threshold
`(4 * β ^ (3 / 2) / α) * √η ≤ 1` and `(4 * β ^ (5 / 2) / α) * √η * ρ ≤ eps0`. -/
theorem norm_gradient_and_dist_le_of_samBasin
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η ρ eps0 : ℝ} {z : E}
    (hη_pos : 0 < η) (hρ_nn : 0 ≤ ρ)
    (hη_rho : (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η ≤ 1)
    (heps0 : (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ ≤ eps0)
    (hz : z ∈ Metric.thickening ζ XStar)
    (hgap : f z - f (Φ z) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2) :
    ‖gradient f z‖ ≤ eps0 ∧ ‖z - Φ z‖ ≤ (1 / α) * eps0 ∧ ‖z - Φ z‖ ≤ ρ := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  obtain ⟨hb1, _, hb3, _, _, hb6⟩ := local_pl_and_lipschitz_bounds hnb sb hz
  have hgrad_le : ‖gradient f z‖ ≤ (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ := by
    have hsq_eq : (2 * sb.beta ^ 2 / α) * ((8 * sb.beta ^ 3 / α) * η * ρ ^ 2) =
        ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ) ^ 2 := by
      have h5 := rpow_half_mul_sq hβ_pos.le (Or.inr rfl)
      simp only [show (5 / 2 : ℝ) ≠ 3 / 2 by norm_num, ↓reduceIte] at h5
      rw [mul_pow, mul_pow, div_pow, mul_pow, h5, Real.sq_sqrt hη_pos.le]; ring
    calc
      ‖gradient f z‖
          ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt ((8 * sb.beta ^ 3 / α) * η * ρ ^ 2) :=
        hb6.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap) (Real.sqrt_nonneg _))
      _ = (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ := by
        rw [← Real.sqrt_mul (by positivity), hsq_eq, Real.sqrt_sq (by positivity)]
  have hgrad_eps0 : ‖gradient f z‖ ≤ eps0 := hgrad_le.trans heps0
  have hdist_eps0 : ‖z - Φ z‖ ≤ (1 / α) * eps0 :=
    hb3.trans (mul_le_mul_of_nonneg_left hgrad_eps0 (by positivity))
  have hdist_rho : ‖z - Φ z‖ ≤ ρ := by
    have hsq_eq : (2 / α) * ((8 * sb.beta ^ 3 / α) * η * ρ ^ 2) =
        ((4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η * ρ) ^ 2 := by
      have h3 := rpow_half_mul_sq hβ_pos.le (Or.inl rfl)
      simp only [↓reduceIte] at h3
      rw [mul_pow, mul_pow, div_pow, mul_pow, h3, Real.sq_sqrt hη_pos.le]; ring
    calc
      ‖z - Φ z‖ ≤ Real.sqrt (2 / α) * Real.sqrt ((8 * sb.beta ^ 3 / α) * η * ρ ^ 2) :=
        hb1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap) (Real.sqrt_nonneg _))
      _ = (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η * ρ := by
        rw [← Real.sqrt_mul (by positivity), hsq_eq, Real.sqrt_sq (by positivity)]
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hη_rho hρ_nn
      _ = ρ := one_mul ρ
  exact ⟨hgrad_eps0, hdist_eps0, hdist_rho⟩

/-- One-step basin preservation for `samStep` starting from a point `x ∈ Metric.thickening ζ XStar`
in the invariant sublevel basin `f x - f (Φ x) ≤ (8 * β ^ 3 / α) * η * ρ ^ 2`. -/
theorem samStep_stay_near_of_basin
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {η η' ρ eps0 : ℝ} {x : E}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_nn : 0 ≤ ρ)
    (hη_rho : (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η ≤ 1)
    (hρ_zeta : 4 * ρ < ζ)
    (heps0 : (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ ≤ eps0)
    (hx : x ∈ Metric.thickening ζ XStar)
    (hgap : f x - f (Φ x) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2)
    {sample : Fin n × ℝ} (hσ : |sample.2| ≤ 1) :
    let xPlus := samStep f fi η η' ρ eps0 x sample
    xPlus ∈ Metric.thickening ζ XStar ∧
    f xPlus - f (Φ xPlus) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2 ∧
    ‖gradient f xPlus‖ ≤ eps0 ∧
    ‖xPlus - Φ xPlus‖ ≤ (1 / α) * eps0 := by
  intro xPlus
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  obtain ⟨hgrad_x, _, hdist_rho_x⟩ :=
    norm_gradient_and_dist_le_of_samBasin hnb sb hη_pos hρ_nn hη_rho heps0 hx hgap
  let vt := samPerturbDir f fi ρ x sample
  have hPhi_mem_xStar : Φ x ∈ XStar := hnb.Phi_mem_xStar x hx
  have hPhi_mem_thick : Φ x ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hPhi_mem_xStar
  have hball_x : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine Metric.ball_subset_thickening hPhi_mem_xStar ζ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - Φ x‖ ≤ ‖z - x‖ + ‖x - Φ x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - Φ x)
    linarith
  have hvt_norm : ‖vt‖ ≤ 2 * sb.beta * ρ := by
    have h1 := norm_samPerturbDir_le (f := f) (ssb.sampleBounds sample.1) hρ_nn hσ hball_x
    have hgi_le : ‖gradient (fi sample.1) x‖ ≤ sb.beta * ρ := by
      have hlip := (ssb.sampleBounds sample.1).lipschitz_gradient x hx (Φ x) hPhi_mem_thick
      rw [gradient_fi_eq_zero_of_mem_xStar her hPhi_mem_xStar, sub_zero] at hlip
      exact hlip.trans (mul_le_mul (ssb.beta_sample_le sample.1) hdist_rho_x
        (norm_nonneg _) hβ_pos.le)
    have hβi_rho := mul_le_mul_of_nonneg_right (ssb.beta_sample_le sample.1) hρ_nn
    dsimp only [vt]; linarith
  have hx_lt_zeta : ‖x - Φ x‖ < ζ := by linarith
  have hxPlus_lt_zeta : ‖(x - η • (gradient f x + vt)) - Φ x‖ < ζ := by
    have hgrad_x_le : ‖gradient f x‖ ≤ sb.beta * ‖x - Φ x‖ :=
      (local_pl_and_lipschitz_bounds hnb sb hx).2.2.2.1
    have htri : ‖(x - η • (gradient f x + vt)) - Φ x‖ ≤
        ‖x - Φ x‖ + ‖η • gradient f x‖ + ‖η • vt‖ := by
      rw [show (x - η • (gradient f x + vt)) - Φ x = (x - Φ x) - η • gradient f x - η • vt by
        rw [smul_add]; abel]
      linarith [norm_sub_le (x - Φ x - η • gradient f x) (η • vt),
        norm_sub_le (x - Φ x) (η • gradient f x)]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le] at htri
    have hβη : sb.beta * η ≤ 1 := (le_div_iff₀' hβ_pos).mp hη_beta
    have h1 : η * ‖gradient f x‖ ≤ ρ :=
      (mul_le_mul_of_nonneg_left hgrad_x_le hη_pos.le).trans
        (by nlinarith [mul_le_mul hβη hdist_rho_x (norm_nonneg _) zero_le_one])
    have h2 : η * ‖vt‖ ≤ 2 * ρ :=
      (mul_le_mul_of_nonneg_left hvt_norm hη_pos.le).trans (by nlinarith)
    linarith
  have hseg : segment ℝ x (x - η • (gradient f x + vt)) ⊆ Metric.thickening ζ XStar :=
    segment_subset_thickening_of_ball hPhi_mem_xStar hx_lt_zeta hxPlus_lt_zeta
  have hMv_rew : (2 * sb.beta / α) * η * (2 * sb.beta * ρ) ^ 2 =
      (8 * sb.beta ^ 3 / α) * η * ρ ^ 2 := by ring
  have hstep_inv := stay_near_of_norm_le hnb sb hη_pos hη_beta hη_alpha
    (inner_samPerturbDir_gradient_eq_zero f fi ρ x sample)
    hvt_norm (hMv_rew.symm ▸ hgap) hseg
  have hstep_eq : xPlus = x - η • (gradient f x + vt) :=
    samStep_of_le_eq_samPerturbDir hgrad_x sample
  rw [hMv_rew] at hstep_inv
  have hmem_succ : xPlus ∈ Metric.thickening ζ XStar := hstep_eq.symm ▸ hstep_inv.1
  have hgap_succ : f xPlus - f (Φ xPlus) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2 :=
    hstep_eq.symm ▸ hstep_inv.2
  obtain ⟨hg1, hd1, _⟩ :=
    norm_gradient_and_dist_le_of_samBasin hnb sb hη_pos hρ_nn hη_rho heps0 hmem_succ hgap_succ
  exact ⟨hmem_succ, hgap_succ, hg1, hd1⟩

/-- Sublevel-set, gradient-norm, and distance-to-minima invariance of `samIterate` along any
bounded-sign perturbation sequence: once initialized with
`f x₀ - f (Φ x₀) ≤ (8 β³ / α) η ρ²`, all iterates remain in `Metric.thickening ζ XStar` and
satisfy `f x_t - f (Φ x_t) ≤ (8 β³ / α) η ρ²`, `‖∇f(x_t)‖ ≤ eps0`, and
`‖x_t - Φ(x_t)‖ ≤ (1 / α) * eps0`. -/
theorem samIterate_stay_near
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {η η' ρ eps0 : ℝ} {x0 : E} {T : ℕ} {samples : Fin T → Fin n × ℝ}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_nn : 0 ≤ ρ)
    (hη_rho : (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η ≤ 1)
    (hρ_zeta : 4 * ρ < ζ)
    (heps0 : (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ ≤ eps0)
    (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hgap0 : f x0 - f (Φ x0) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2)
    (hσ : ∀ s : Fin T, |(samples s).2| ≤ 1) :
    ∀ (t : ℕ) (ht : t ≤ T),
      let xt := samIterate f fi η η' ρ eps0 x0 samples t ht
      xt ∈ Metric.thickening ζ XStar ∧
      f xt - f (Φ xt) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2 ∧
      ‖gradient f xt‖ ≤ eps0 ∧
      ‖xt - Φ xt‖ ≤ (1 / α) * eps0 := by
  intro t
  induction t with
  | zero =>
    intro ht
    obtain ⟨hg0, hd0, _⟩ :=
      norm_gradient_and_dist_le_of_samBasin hnb sb hη_pos hρ_nn hη_rho heps0 hx0 hgap0
    simpa only [samIterate_zero] using ⟨hx0, hgap0, hg0, hd0⟩
  | succ t ih =>
    intro ht
    obtain ⟨hmem_t, hgap_t, _, _⟩ := ih (Nat.le_of_succ_le ht)
    rw [samIterate_succ]
    exact samStep_stay_near_of_basin hnb sb her ssb hη_pos hη_beta hη_alpha hρ_nn hη_rho hρ_zeta
      heps0 hmem_t hgap_t (hσ ⟨t, Nat.lt_of_succ_le ht⟩)

end StayNear

section TraceGradientExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma norm_clm_apply_sub_le
    {A₁ A₂ : E →L[ℝ] E} {u₁ u₂ : E} {LA MA Mu Lu d : ℝ}
    (hLA : ‖A₁ - A₂‖ ≤ LA * d) (hMA : ‖A₂‖ ≤ MA)
    (hMu : ‖u₁‖ ≤ Mu) (hLu : ‖u₁ - u₂‖ ≤ Lu * d)
    (hLA_nn : 0 ≤ LA * d) (hMA_nn : 0 ≤ MA) :
    ‖A₁ u₁ - A₂ u₂‖ ≤ (LA * Mu + MA * Lu) * d := by
  have hdecomp : A₁ u₁ - A₂ u₂ = (A₁ - A₂) u₁ + A₂ (u₁ - u₂) := by
    simp [sub_apply, map_sub]
  rw [hdecomp]
  calc
    ‖(A₁ - A₂) u₁ + A₂ (u₁ - u₂)‖ ≤ ‖(A₁ - A₂) u₁‖ + ‖A₂ (u₁ - u₂)‖ := norm_add_le _ _
    _ ≤ ‖A₁ - A₂‖ * ‖u₁‖ + ‖A₂‖ * ‖u₁ - u₂‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (LA * d) * Mu + MA * (Lu * d) :=
      add_le_add (mul_le_mul hLA hMu (norm_nonneg _) hLA_nn)
        (mul_le_mul hMA hLu (norm_nonneg _) hMA_nn)
    _ = (LA * Mu + MA * Lu) * d := by ring

private lemma sum_fderiv_Phi_fderiv2_gradient_eq_finrank_mul
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    let u_i : Fin n → E := fun i ↦ (‖gradient (p i) xStar‖⁻¹) • gradient (p i) xStar
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        fderiv ℝ Φ xStar (fderiv ℝ (fderiv ℝ (gradient (fi i))) xStar (u_i i) (u_i i)) =
      (Module.finrank ℝ E : ℝ) •
        fderiv ℝ Φ xStar (gradient (normalizedHessianTrace f) xStar) := by
  intro u_i
  let U := Metric.thickening ζ XStar
  have hx_mem : xStar ∈ U := Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hU_nhds : U ∈ 𝓝 xStar := Metric.isOpen_thickening.mem_nhds hx_mem
  have hfix : Φ xStar = xStar := hnb.Phi_eq_self_of_mem xStar hxStar
  have hd_Phi : DifferentiableAt ℝ Φ xStar :=
    (hnb.contDiffOn_Phi.contDiffAt hU_nhds).differentiableAt (by decide)
  have hsa_Phi : IsSelfAdjoint (fderiv ℝ Φ xStar) :=
    isSelfAdjoint_fderiv_Phi_of_mem_xStar hnb sb hxStar
  let g₁ : E → ℝ := fun z ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u_i i, TauCeti.hessianOperator (fi i) z (u_i i)⟫
  let g₂ : E → ℝ := fun z ↦ (Module.finrank ℝ E : ℝ) * normalizedHessianTrace f z
  have hc3_fi : ∀ i : Fin n, ContDiffAt ℝ 3 (fi i) xStar := fun i ↦
    ((ssb.contDiffOn_fi i).contDiffAt hU_nhds).of_le (by norm_num)
  have hterm_diff : ∀ i : Fin n,
      DifferentiableAt ℝ (fun z ↦ ⟪u_i i, TauCeti.hessianOperator (fi i) z (u_i i)⟫) xStar := by
    intro i
    have hH : DifferentiableAt ℝ (TauCeti.hessianOperator (fi i)) xStar :=
      ((hc3_fi i).contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (differentiableAt_const (u_i i)).inner ℝ (hH.clm_apply (differentiableAt_const (u_i i)))
  have hg₁_fderiv : HasFDerivAt g₁
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        fderiv ℝ (fun z ↦ ⟪u_i i, TauCeti.hessianOperator (fi i) z (u_i i)⟫) xStar) xStar := by
    simpa [g₁] using
      (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hterm_diff i).hasFDerivAt).const_mul (n : ℝ)⁻¹
  have hg₁_grad : gradient g₁ xStar =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (gradient (fi i))) xStar (u_i i) (u_i i) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hg₁_fderiv.fderiv, smul_apply, sum_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← gradient_inner_hessianOperator_self (hc3_fi i) (u_i i), inner_gradient_left]
  have hg₂_fderiv : HasFDerivAt g₂
      ((Module.finrank ℝ E : ℝ) • fderiv ℝ (normalizedHessianTrace f) xStar) xStar := by
    have htr := differentiableAt_normalizedHessianTrace
      ((hnb.contDiffOn_f.contDiffAt hU_nhds).of_le (by norm_num))
    simpa [g₂] using htr.hasFDerivAt.const_mul (Module.finrank ℝ E : ℝ)
  have hg₂_grad : gradient g₂ xStar =
      (Module.finrank ℝ E : ℝ) • gradient (normalizedHessianTrace f) xStar := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hg₂_fderiv.fderiv, smul_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, inner_gradient_left]
  have hu_norm : ∀ i : Fin n, ‖u_i i‖ = 1 := fun i ↦ by
    dsimp only [u_i]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (her.gradient_p_ne_zero xStar hxStar i))]
  have hsum_lam : ∀ z ∈ XStar,
      let uz : Fin n → E := fun i ↦ (‖gradient (p i) z‖⁻¹) • gradient (p i) z
      let lamz : Fin n → ℝ := fun i ↦
        (1 / (n : ℝ)) * deriv (deriv (fun w ↦ ell w (y i))) (y i) * ‖gradient (p i) z‖ ^ 2
      g₁ z = ∑ i : Fin n, lamz i * ⟪uz i, u_i i⟫ ^ 2 ∧ g₂ z = ∑ i : Fin n, lamz i := by
    intro z hz uz lamz
    have hz_nhds : U ∈ 𝓝 z :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hnb.zeta_pos XStar hz)
    have hp_z : ∀ i : Fin n, ContDiffAt ℝ 2 (p i) z := fun i ↦ (ssb.contDiffOn_p i).contDiffAt
      hz_nhds
    have hell_z : ∀ i : Fin n, ContDiffAt ℝ 2 (fun w ↦ ell w (y i)) (y i) :=
      fun i ↦ (ssb.contDiff_ell i).contDiffAt
    have hhess_z := (empiricalRisk_hessian_decomp her hz hp_z hell_z).1
    have htr_z := empiricalRisk_trace_hessian_eq_sum her hz hp_z hell_z
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr her.n_pos.ne'
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]
      have hsum_z : (∑ i : Fin n, ⟪u_i i, TauCeti.hessianOperator (fi i) z (u_i i)⟫) =
          (n : ℝ) * ∑ i : Fin n, lamz i * ⟪uz i, u_i i⟫ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hhess_z i (u_i i), inner_smul_right, real_inner_comm (u_i i) (uz i)]
          ring
      rw [hsum_z, inv_mul_cancel_left₀ hn_ne]
    · dsimp only [g₂]; rw [finrank_mul_normalizedHessianTrace, htr_z]
  have hle_on_xStar : ∀ z ∈ XStar, g₁ z ≤ g₂ z := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hsum_lam z hz
    rw [h1, h2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_nn : 0 ≤ (1 / (n : ℝ)) * deriv (deriv (fun w ↦ ell w (y i))) (y i) *
        ‖gradient (p i) z‖ ^ 2 := by
      have h2pos := her.ell_second_deriv_pos (y i); positivity
    have huz_norm : ‖(‖gradient (p i) z‖⁻¹) • gradient (p i) z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (her.gradient_p_ne_zero z hz i))]
    have hcs : |⟪(‖gradient (p i) z‖⁻¹) • gradient (p i) z, u_i i⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [huz_norm, hu_norm i, mul_one])
    have hsq_le : ⟪(‖gradient (p i) z‖⁻¹) • gradient (p i) z, u_i i⟫ ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪(‖gradient (p i) z‖⁻¹) • gradient (p i) z, u_i i⟫]
    exact mul_le_of_le_one_right hlam_nn hsq_le
  have heq_xStar : g₁ xStar = g₂ xStar := by
    obtain ⟨h1, h2⟩ := hsum_lam xStar hxStar
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_self_eq_norm_sq, hu_norm i]; ring
  have hmin : IsLocalMin (fun z ↦ g₂ (Φ z) - g₁ (Φ z)) xStar := by
    filter_upwards [hU_nhds] with z hz
    rw [hfix, heq_xStar, sub_self, sub_nonneg]
    exact hle_on_xStar (Φ z) (hnb.Phi_mem_xStar z hz)
  have hd_g₁ : HasFDerivAt (fun z ↦ g₁ (Φ z))
      ((fderiv ℝ g₁ xStar).comp (fderiv ℝ Φ xStar)) xStar := by
    have h1 : HasFDerivAt g₁ (fderiv ℝ g₁ xStar) (Φ xStar) :=
      hfix.symm ▸ hg₁_fderiv.differentiableAt.hasFDerivAt
    exact h1.comp xStar hd_Phi.hasFDerivAt
  have hd_g₂ : HasFDerivAt (fun z ↦ g₂ (Φ z))
      ((fderiv ℝ g₂ xStar).comp (fderiv ℝ Φ xStar)) xStar := by
    have h1 : HasFDerivAt g₂ (fderiv ℝ g₂ xStar) (Φ xStar) :=
      hfix.symm ▸ hg₂_fderiv.differentiableAt.hasFDerivAt
    exact h1.comp xStar hd_Phi.hasFDerivAt
  have hd_diff := hd_g₂.fun_sub hd_g₁
  have hzero_clm : (fderiv ℝ g₂ xStar).comp (fderiv ℝ Φ xStar) =
      (fderiv ℝ g₁ xStar).comp (fderiv ℝ Φ xStar) :=
    sub_eq_zero.mp (hd_diff.fderiv.symm.trans hmin.fderiv_eq_zero)
  have hadj_eq : (fderiv ℝ Φ xStar).adjoint (gradient g₁ xStar) =
      (fderiv ℝ Φ xStar).adjoint (gradient g₂ xStar) := by
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      inner_gradient_left, inner_gradient_left]
    exact DFunLike.congr_fun hzero_clm.symm v
  rw [hsa_Phi.adjoint_eq] at hadj_eq
  rw [← map_sum, ← map_smul, ← hg₁_grad, hadj_eq, hg₂_grad, map_smul]

/-- Mean-value Lipschitz bound on normalized prediction gradients `∇pᵢ / ‖∇pᵢ‖` between `x` and
`Φ(x)` derived from `SampleSmoothnessBounds` whenever `x ∈ Metric.thickening ζ XStar` and
`‖x - Φ(x)‖ < ζ`. -/
theorem norm_unitGrad_p_sub_le
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {sb : SmoothnessBounds f Φ XStar ζ}
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) (hx_dist : ‖x - Φ x‖ < ζ) (i : Fin n) :
    ‖(‖gradient (p i) x‖⁻¹) • gradient (p i) x -
        (‖gradient (p i) (Φ x)‖⁻¹) • gradient (p i) (Φ x)‖ ≤
      ssb.bound_du * ‖x - Φ x‖ := by
  have hsub : Metric.ball (Φ x) ζ ⊆ Metric.thickening ζ XStar :=
    Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ
  exact (convex_ball (Φ x) ζ).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ssb.differentiableAt_unitGrad_p i z (hsub hz))
    (fun z hz ↦ ssb.norm_fderiv_unitGrad_p_le i z (hsub hz))
    (Metric.mem_ball_self hnb.zeta_pos)
    (by simpa only [Metric.mem_ball, dist_eq_norm] using hx_dist)

/-- Expected projected sharpness-aware perturbation direction (`Lemma 11`): under
`LocalMinimaNeighborhood`, `SmoothnessBounds`, `EmpiricalRiskLoss`, `SampleSmoothnessBounds`, and
the Remark 2 nonvanishing sample gradient condition `∀ i, ∇fᵢ(x) ≠ 0`, when `‖x - Φ x‖ < ζ` and
`closedBall x ρ ⊆ Metric.thickening ζ XStar`, we have
`𝔼[DΦ(x) v_sam] = (1 / 2) d ρ² DΦ(Φ(x)) ∇tr̄(f)(Φ(x)) + O(L₁ L₂ d ρ² ‖x - Φ(x)‖ + L₀ ρ³)`. -/
theorem sam_trace_gradient_expectation
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {ρ : ℝ} {x : E}
    (hρ_nn : 0 ≤ ρ)
    (hx_dist : ‖x - Φ x‖ < ζ)
    (hball : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar)
    (hwd : ∀ i : Fin n, gradient (fi i) x ≠ 0) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, her.n_pos⟩, Finset.mem_univ _⟩
    let L0 : ℝ := Finset.univ.sup' hne fun i ↦
      sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f +
        sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f
    let L2 : ℝ := Finset.univ.sup' hne fun i ↦ sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f
    ‖∫ sample : Fin n × ℝ, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample) ∂samStepMeasure n -
        ((1 / 2) * (Module.finrank ℝ E : ℝ) * ρ ^ 2) •
          fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))‖ ≤
      ssb.bound_du * L2 * (Module.finrank ℝ E : ℝ) * ρ ^ 2 * ‖x - Φ x‖ +
        (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3 := by
  intro hne L0 L2
  let U := Metric.thickening ζ XStar
  have hx_mem : x ∈ U := hball (Metric.mem_closedBall_self hρ_nn)
  have hxStar : Φ x ∈ XStar := hnb.Phi_mem_xStar x hx_mem
  have hxStar_mem : Φ x ∈ U := Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hU_nhds_x : U ∈ 𝓝 x := Metric.isOpen_thickening.mem_nhds hx_mem
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr her.n_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos_real.ne'
  let per : Fin n → E := fun i ↦ (‖gradient (fi i) x‖⁻¹) • gradient (fi i) x
  let ux : Fin n → E := fun i ↦ (‖gradient (p i) x‖⁻¹) • gradient (p i) x
  let uStar : Fin n → E := fun i ↦ (‖gradient (p i) (Φ x)‖⁻¹) • gradient (p i) (Φ x)
  have hper_norm : ∀ i : Fin n, ‖per i‖ = 1 := fun i ↦ by
    dsimp only [per]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwd i))]
  have hgrad_sum : (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fi i) x = gradient f x := by
    have hdiff_i : ∀ i : Fin n, DifferentiableAt ℝ (fi i) x := fun i ↦
      ((ssb.contDiffOn_fi i).contDiffAt hU_nhds_x).differentiableAt (by decide)
    have hf_d : HasFDerivAt f ((1 / (n : ℝ)) • ∑ i : Fin n, fderiv ℝ (fi i) x) x := by
      rw [funext her.f_eq]
      simpa using (HasFDerivAt.fun_sum fun i _ ↦ (hdiff_i i).hasFDerivAt).const_mul (1 / (n : ℝ))
    symm; apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, hf_d.fderiv, smul_apply, sum_apply, one_div, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (inner_gradient_left).symm
  have hL0_le : ∀ i : Fin n, sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f +
      sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f ≤ L0 := fun i ↦
    Finset.le_sup' (f := fun j ↦ sb.bound_d2Phi * (ssb.sampleBounds j).bound_d3f +
      sb.bound_dPhi * (ssb.sampleBounds j).bound_d4f) (Finset.mem_univ i)
  have hL2_le : ∀ i : Fin n, sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f ≤ L2 := fun i ↦
    Finset.le_sup' (f := fun j ↦ sb.bound_dPhi * (ssb.sampleBounds j).bound_d3f)
      (Finset.mem_univ i)
  let term_x : E := ((1 / 2) * ρ ^ 2) • (n : ℝ)⁻¹ •
    ∑ i : Fin n, fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i))
  let term_Star_per : E := ((1 / 2) * ρ ^ 2) • (n : ℝ)⁻¹ •
    ∑ i : Fin n, fderiv ℝ Φ (Φ x) (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i))
  let term_Star_u : E := ((1 / 2) * ρ ^ 2) • (n : ℝ)⁻¹ •
    ∑ i : Fin n,
      fderiv ℝ Φ (Φ x) (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (uStar i) (uStar i))
  have hstep1 :
      ‖∫ sample : Fin n × ℝ, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample) ∂samStepMeasure n -
          term_x‖ ≤ (1 / 6) * L0 * ρ ^ 3 := by
    rw [integral_samStepMeasure]
    have hproj : ∀ (i : Fin n) (σ : ℝ),
        fderiv ℝ Φ x (samPerturbDir f fi ρ x (i, σ)) =
          fderiv ℝ Φ x (gradient (fi i) (x + (ρ * σ) • per i)) := fun i σ ↦
      fderiv_Phi_apply_projPerp_gradient hnb hx_mem _
    simp_rw [hproj]
    let rem : Fin n → ℝ → E := fun i σ ↦
      gradient (fi i) (x + (ρ * σ) • per i) - gradient (fi i) x -
        fderiv ℝ (gradient (fi i)) x ((ρ * σ) • per i) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (gradient (fi i))) x ((ρ * σ) • per i) ((ρ * σ) • per i)
    have hpair_eq : ∀ i : Fin n,
        (1 / 2 : ℝ) • fderiv ℝ Φ x (gradient (fi i) (x + (ρ * (-1)) • per i)) +
          (1 / 2 : ℝ) • fderiv ℝ Φ x (gradient (fi i) (x + (ρ * 1) • per i)) =
          fderiv ℝ Φ x (gradient (fi i) x) +
            ((1 / 2) * ρ ^ 2) •
              fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) +
            ((1 / 2 : ℝ) • fderiv ℝ Φ x (rem i (-1)) +
              (1 / 2 : ℝ) • fderiv ℝ Φ x (rem i 1)) := fun i ↦ by
      have h_expand : ∀ σ : ℝ,
          fderiv ℝ Φ x (gradient (fi i) (x + (ρ * σ) • per i)) =
            fderiv ℝ Φ x (gradient (fi i) x) +
              (ρ * σ) • fderiv ℝ Φ x (fderiv ℝ (gradient (fi i)) x (per i)) +
              ((1 / 2) * (ρ * σ) ^ 2) •
                fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) +
              fderiv ℝ Φ x (rem i σ) := fun σ ↦ by
        let B := fderiv ℝ (fderiv ℝ (gradient (fi i))) x
        have hrew : gradient (fi i) (x + (ρ * σ) • per i) =
            gradient (fi i) x + (ρ * σ) • fderiv ℝ (gradient (fi i)) x (per i) +
              ((1 / 2) * (ρ * σ) ^ 2) • B (per i) (per i) + rem i σ := by
          have h1 : fderiv ℝ (gradient (fi i)) x ((ρ * σ) • per i) =
              (ρ * σ) • fderiv ℝ (gradient (fi i)) x (per i) :=
            (fderiv ℝ (gradient (fi i)) x).map_smul _ _
          have h2 : (1 / 2 : ℝ) • B ((ρ * σ) • per i) ((ρ * σ) • per i) =
              ((1 / 2) * (ρ * σ) ^ 2) • B (per i) (per i) := by
            rw [(B _).map_smul, B.map_smul, smul_apply, smul_smul, smul_smul]; congr 1; ring
          dsimp only [rem]; rw [h1, h2]; abel
        rw [hrew, map_add, map_add, map_add, (fderiv ℝ Φ x).map_smul (ρ * σ),
          (fderiv ℝ Φ x).map_smul ((1 / 2) * (ρ * σ) ^ 2)]
      rw [h_expand (-1), h_expand 1]; module
    simp_rw [hpair_eq]
    have hsplit_sum :
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (fderiv ℝ Φ x (gradient (fi i) x) +
            ((1 / 2) * ρ ^ 2) •
              fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) +
            ((1 / 2 : ℝ) • fderiv ℝ Φ x (rem i (-1)) +
              (1 / 2 : ℝ) • fderiv ℝ Φ x (rem i 1))) =
        ((n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ Φ x (gradient (fi i) x)) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n, ((1 / 2) * ρ ^ 2) •
            fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i))) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((1 / 2 : ℝ) • fderiv ℝ Φ x (rem i (-1)) +
              (1 / 2 : ℝ) • fderiv ℝ Φ x (rem i 1))) := by
      simp only [Finset.sum_add_distrib, smul_add]
    have hfirst_zero : (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ Φ x (gradient (fi i) x) = 0 := by
      rw [← map_sum, ← map_smul, hgrad_sum, fderiv_Phi_apply_gradient_eq_zero hnb hx_mem]
    have hsecond_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, ((1 / 2) * ρ ^ 2) •
        fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) = term_x := by
      dsimp only [term_x]; rw [← Finset.smul_sum, smul_comm]
    rw [hsplit_sum, hfirst_zero, zero_add, hsecond_eq, add_sub_cancel_left]
    have hrem_bound : ∀ i : Fin n, ∀ σ : ℝ, |σ| = 1 →
        ‖fderiv ℝ Φ x (rem i σ)‖ ≤ (1 / 6) * L0 * ρ ^ 3 := fun i σ hσ ↦ by
      have hnorm_step : ‖(ρ * σ) • per i‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nn, hσ, hper_norm i, mul_one,
          mul_one]
      have hseg_i : segment ℝ x (x + (ρ * σ) • per i) ⊆ U := by
        refine ((convex_closedBall x ρ).segment_subset (Metric.mem_closedBall_self hρ_nn) ?_).trans
          hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnorm_step]
      have htaylor :=
        gradient_taylor_second_order_bound (ssb.contDiffOn_fi i) (ssb.sampleBounds i) hseg_i
      rw [hnorm_step] at htaylor
      have hL0_i : sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f ≤ L0 := by
        have hpos : 0 ≤ sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f :=
          mul_nonneg sb.bound_d2Phi_pos.le (ssb.sampleBounds i).bound_d3f_pos.le
        linarith [hL0_le i]
      calc
        ‖fderiv ℝ Φ x (rem i σ)‖ ≤ ‖fderiv ℝ Φ x‖ * ‖rem i σ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ sb.bound_dPhi * ((1 / 6) * (ssb.sampleBounds i).bound_d4f * ρ ^ 3) :=
          mul_le_mul (sb.norm_fderiv_Phi_le x hx_mem) htaylor (norm_nonneg _) sb.bound_dPhi_pos.le
        _ ≤ (1 / 6) * L0 * ρ ^ 3 := by
          have hρ3 : 0 ≤ ρ ^ 3 := pow_nonneg hρ_nn 3; nlinarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos_real.le)]
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n,
          ((1 / 2 : ℝ) • fderiv ℝ Φ x (rem i (-1)) + (1 / 2 : ℝ) • fderiv ℝ Φ x (rem i 1))‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖(1 / 2 : ℝ) • fderiv ℝ Φ x (rem i (-1)) + (1 / 2 : ℝ) • fderiv ℝ Φ x (rem i 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos_real.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((1 / 6) * L0 * ρ ^ 3) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr hn_pos_real.le)
        have hm := hrem_bound i (-1) (by simp)
        have hp := hrem_bound i 1 (by simp)
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
      _ = (1 / 6) * L0 * ρ ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_ne]
  have hstep2 : ‖term_x - term_Star_per‖ ≤ (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ := by
    dsimp only [term_x, term_Star_per]
    rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.mpr hn_pos_real.le)]
    have hterm_le : ∀ i : Fin n,
        ‖fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) -
            fderiv ℝ Φ (Φ x) (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i))‖ ≤
          L0 * ‖x - Φ x‖ := fun i ↦ by
      have hMu : ‖fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)‖ ≤
          (ssb.sampleBounds i).bound_d3f :=
        ((fderiv ℝ (fderiv ℝ (gradient (fi i))) x).le_opNorm₂ _ _).trans (by
          simpa [hper_norm i] using (ssb.sampleBounds i).norm_fderiv2_gradient_le x hx_mem)
      have hLu : ‖fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i) -
            fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i)‖ ≤
          (ssb.sampleBounds i).bound_d4f * ‖x - Φ x‖ := by
        let D := fderiv ℝ (fderiv ℝ (gradient (fi i))) x -
          fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x)
        exact (D.le_opNorm₂ (per i) (per i)).trans (by
          simpa [hper_norm i] using
            (ssb.sampleBounds i).lipschitz_fderiv2_gradient x hx_mem _ hxStar_mem)
      exact (norm_clm_apply_sub_le (sb.lipschitz_fderiv_Phi x hx_mem (Φ x) hxStar_mem)
        (sb.norm_fderiv_Phi_le (Φ x) hxStar_mem) hMu hLu
        (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg _)) sb.bound_dPhi_pos.le).trans
        (mul_le_mul_of_nonneg_right (hL0_le i) (norm_nonneg _))
    calc
      (1 / 2) * ρ ^ 2 * ((n : ℝ)⁻¹ * ‖∑ i : Fin n,
          (fderiv ℝ Φ x (fderiv ℝ (fderiv ℝ (gradient (fi i))) x (per i) (per i)) -
            fderiv ℝ Φ (Φ x)
              (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i)))‖)
          ≤ (1 / 2) * ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, (L0 * ‖x - Φ x‖)) := by
        gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
      _ = (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_ne]; ring
  have hstep3 :
      ‖term_Star_per - term_Star_u‖ ≤
        ssb.bound_du * L2 * (Module.finrank ℝ E : ℝ) * ρ ^ 2 * ‖x - Φ x‖ := by
    dsimp only [term_Star_per, term_Star_u]
    rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.mpr hn_pos_real.le)]
    have hdir_le : ∀ i : Fin n,
        ‖fderiv ℝ Φ (Φ x) (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i)) -
            fderiv ℝ Φ (Φ x)
              (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (uStar i) (uStar i))‖ ≤
          2 * ssb.bound_du * L2 * ‖x - Φ x‖ := fun i ↦ by
      let ci : ℝ := deriv (fun w ↦ ell w (y i)) (p i x)
      have hgfi : gradient (fi i) x = ci • gradient (p i) x :=
        gradient_fi_eq_deriv_smul her
          (((ssb.contDiffOn_p i).contDiffAt hU_nhds_x).differentiableAt (by decide))
          ((ssb.contDiff_ell i).contDiffAt.differentiableAt (by decide))
      have hci_ne : ci ≠ 0 := fun h0 ↦ hwd i (by rw [hgfi, h0, zero_smul])
      have hgpi_ne : gradient (p i) x ≠ 0 := fun h0 ↦ hwd i (by rw [hgfi, h0, smul_zero])
      have hper_eq_sign : per i = (ci / |ci|) • ux i := by
        dsimp only [per, ux]
        rw [hgfi, norm_smul, Real.norm_eq_abs, smul_smul, smul_smul]
        congr 1; field_simp [abs_ne_zero.mpr hci_ne, norm_ne_zero_iff.mpr hgpi_ne]
      let Bi := fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x)
      have hBi_eq : Bi (per i) (per i) = Bi (ux i) (ux i) := by
        rw [hper_eq_sign, (Bi _).map_smul, Bi.map_smul, smul_apply, smul_smul, ← sq,
          div_pow, sq_abs, div_self (pow_ne_zero 2 hci_ne), one_smul]
      have hux_norm : ‖ux i‖ = 1 := by
        dsimp only [ux]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgpi_ne)]
      have huStar_norm : ‖uStar i‖ = 1 := by
        dsimp only [uStar]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (her.gradient_p_ne_zero (Φ x) hxStar i))]
      have hBi_norm : ‖Bi (ux i) (ux i) - Bi (uStar i) (uStar i)‖ ≤
          2 * (ssb.sampleBounds i).bound_d3f * ‖ux i - uStar i‖ := by
        have hdiff : Bi (ux i) (ux i) - Bi (uStar i) (uStar i) =
            Bi (ux i - uStar i) (ux i) + Bi (uStar i) (ux i - uStar i) := by
          simp [map_sub, sub_apply]
        have h1 : ‖Bi (ux i - uStar i) (ux i)‖ ≤ ‖Bi‖ * ‖ux i - uStar i‖ := by
          simpa [hux_norm] using Bi.le_opNorm₂ (ux i - uStar i) (ux i)
        have h2 : ‖Bi (uStar i) (ux i - uStar i)‖ ≤ ‖Bi‖ * ‖ux i - uStar i‖ := by
          simpa [huStar_norm] using Bi.le_opNorm₂ (uStar i) (ux i - uStar i)
        have hBi_op : ‖Bi‖ ≤ (ssb.sampleBounds i).bound_d3f :=
          (ssb.sampleBounds i).norm_fderiv2_gradient_le (Φ x) hxStar_mem
        rw [hdiff]
        exact (norm_add_le _ _).trans (by
          linarith [mul_le_mul_of_nonneg_right hBi_op (norm_nonneg (ux i - uStar i))])
      have hL2_i : sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f ≤ L2 := hL2_le i
      have hL2_nn : 0 ≤ L2 :=
        (mul_nonneg sb.bound_dPhi_pos.le (ssb.sampleBounds i).bound_d3f_pos.le).trans hL2_i
      have hu_lip_i : ‖ux i - uStar i‖ ≤ ssb.bound_du * ‖x - Φ x‖ :=
        norm_unitGrad_p_sub_le hnb ssb hx_mem hx_dist i
      rw [show fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) = Bi from rfl, hBi_eq, ← map_sub]
      calc
        ‖fderiv ℝ Φ (Φ x) (Bi (ux i) (ux i) - Bi (uStar i) (uStar i))‖
            ≤ ‖fderiv ℝ Φ (Φ x)‖ * ‖Bi (ux i) (ux i) - Bi (uStar i) (uStar i)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ sb.bound_dPhi * (2 * (ssb.sampleBounds i).bound_d3f * ‖ux i - uStar i‖) :=
          mul_le_mul (sb.norm_fderiv_Phi_le (Φ x) hxStar_mem) hBi_norm (norm_nonneg _)
            sb.bound_dPhi_pos.le
        _ ≤ 2 * L2 * ‖ux i - uStar i‖ := by
          have : sb.bound_dPhi * (2 * (ssb.sampleBounds i).bound_d3f * ‖ux i - uStar i‖) =
              2 * (sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f) * ‖ux i - uStar i‖ := by ring
          rw [this]; gcongr
        _ ≤ 2 * L2 * (ssb.bound_du * ‖x - Φ x‖) :=
          mul_le_mul_of_nonneg_left hu_lip_i (by positivity)
        _ = 2 * ssb.bound_du * L2 * ‖x - Φ x‖ := by ring
    have hL2_nn : 0 ≤ L2 :=
      (mul_nonneg sb.bound_dPhi_pos.le (ssb.sampleBounds ⟨0, her.n_pos⟩).bound_d3f_pos.le).trans
        (hL2_le ⟨0, her.n_pos⟩)
    have hdu_nn : 0 ≤ ssb.bound_du := ssb.bound_du_pos.le
    have hd_ge_one : (1 : ℝ) ≤ Module.finrank ℝ E :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℝ) (M := E))
    calc
      (1 / 2) * ρ ^ 2 * ((n : ℝ)⁻¹ * ‖∑ i : Fin n,
          (fderiv ℝ Φ (Φ x)
              (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (per i) (per i)) -
            fderiv ℝ Φ (Φ x)
              (fderiv ℝ (fderiv ℝ (gradient (fi i))) (Φ x) (uStar i) (uStar i)))‖)
          ≤ (1 / 2) * ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * ssb.bound_du * L2 * ‖x - Φ x‖)) := by
        gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdir_le i)
      _ = ssb.bound_du * L2 * 1 * ρ ^ 2 * ‖x - Φ x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_ne]; ring
      _ ≤ ssb.bound_du * L2 * (Module.finrank ℝ E : ℝ) * ρ ^ 2 * ‖x - Φ x‖ := by gcongr
  have hstep4 : term_Star_u =
      ((1 / 2) * (Module.finrank ℝ E : ℝ) * ρ ^ 2) •
        fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x)) := by
    dsimp only [term_Star_u]
    rw [sum_fderiv_Phi_fderiv2_gradient_eq_finrank_mul hnb sb her ssb hxStar, smul_smul]
    congr 1; ring
  rw [← hstep4]
  let I_val := ∫ sample : Fin n × ℝ, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample) ∂samStepMeasure n
  have hsplit : I_val - term_Star_u =
      (I_val - term_x) + (term_x - term_Star_per) + (term_Star_per - term_Star_u) := by abel
  rw [hsplit]
  have htri : ‖(I_val - term_x) + (term_x - term_Star_per) + (term_Star_per - term_Star_u)‖ ≤
      ‖I_val - term_x‖ + ‖term_x - term_Star_per‖ + ‖term_Star_per - term_Star_u‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [htri, hstep1, hstep2, hstep3]

end TraceGradientExpectation

end Papers.arxiv_2305_15659
