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


public import Papers.arxiv_2308_10303.EuclideanPowerWeight
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Corollary 6: Critical Logarithmic Improved Hardy Inequalities on the Unit Ball

This module formalizes **Corollary 6** (`\label{cor3}`, `main.tex:270-286`) in the critical case
$p = N \ge 2$ on the unit ball $B_1(0) \subset \mathbb{R}^N$ with logarithmic weight
$\rho(x) = -\log |x|$:

* Exact differential identities on $\mathbb{R}^N \setminus \{0\}$: `contDiffAt_neg_log_norm`,
  `gradient_neg_log_norm_eq`, `mgradient_neg_log_norm_eq`, `norm_mgradient_neg_log_norm`, and
  `pLaplaceBeltrami_neg_log_norm_eq_zero` ($\Delta_N(-\log |x|) = 0$).
* Weak weight and remainder criteria: `weakSuperharmonicWeight_neg_log_norm` and
  `weakRemainderSubsolution_neg_log_norm_of_pde` (with repaired `+`, `\log |x|`, and
  `\varphi^{N-1}`, documented in `README.md#formalization-notes`).
* **Corollary 6 on punctured domains** (`corollary5_critical_punctured_cc1`): open subsets
  $\Omega \subseteq B_1(0) \setminus \{0\}$.
* **Corollary 6 on the full unit ball** (`corollary5_critical_ball_cc1`): full unit ball
  $B_1(0)$ under the sharp integrability condition $\alpha < N - 1$, proved via a dyadic-shell
  logarithmic cutoff approximation.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

section Corollary5

variable {N : ℕ}

/-- Smoothness (`C^1`) of `x ↦ -Real.log ‖x‖` at any `x ≠ 0` in `ℝ^N`. -/
theorem contDiffAt_neg_log_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x := by
  have hxsq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2))
      x :=
    contDiffAt_const.mul ((((contDiff_norm_sq ℝ).of_le le_top).contDiffAt).log hxsq)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.log_pow]
  ring

/-- Fréchet derivative of `x ↦ -Real.log ‖x‖` at `x ≠ 0`. -/
private theorem hasFDerivAt_neg_log_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖)
      (-(‖x‖ ^ (-2 : ℝ)) • innerSL ℝ x) x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
      ((1 * ‖x‖ ^ ((1 : ℝ) - 2)) • innerSL ℝ x) x := by
    have h := TauCeti.hasFDerivAt_norm_rpow_of_ne (1 : ℝ) hx
    simpa only [Real.rpow_one] using h
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.log ‖y‖)
      ((‖x‖)⁻¹ • ((1 * ‖x‖ ^ ((1 : ℝ) - 2)) • innerSL ℝ x)) x :=
    (Real.hasDerivAt_log hxpos.ne').comp_hasFDerivAt x hnorm
  have hneg := hlog.neg
  convert hneg using 1
  rw [smul_smul, ← neg_smul]
  congr 1
  rw [one_mul, ← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxpos]
  norm_num

/-- Gradient of `x ↦ -Real.log ‖x‖` at `x ≠ 0` in `ℝ^N`. -/
theorem gradient_neg_log_norm_eq {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x = -(‖x‖ ^ (-2 : ℝ)) • x := by
  rw [gradient, (hasFDerivAt_neg_log_norm hx).fderiv]
  apply ext_inner_right ℝ; intro v
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [neg_smul, neg_apply, smul_apply, innerSL_apply_apply, inner_neg_left,
    real_inner_smul_left, smul_eq_mul]

/-- Manifold gradient of `x ↦ -Real.log ‖x‖` at `x ≠ 0` in `ℝ^N`. -/
theorem mgradient_neg_log_norm_eq {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x =
      -(‖x‖ ^ (-2 : ℝ)) • x := by
  rw [mgradient_euclidean_eq_gradient, gradient_neg_log_norm_eq hx]

/-- Norm of the gradient of `x ↦ -Real.log ‖x‖` at `x ≠ 0`: `‖∇(-log ‖x‖)‖ = ‖x‖⁻¹`. -/
theorem norm_mgradient_neg_log_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x‖ = ‖x‖⁻¹ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_mgradient_euclidean, gradient_neg_log_norm_eq hx, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), ← Real.rpow_add_one hxpos.ne',
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]

/-- The critical `N`-Laplacian of `-log ‖x‖` vanishes on `ℝ^N \ {0}`:
`Δ_N(-log ‖x‖) = 0`. -/
theorem pLaplaceBeltrami_neg_log_norm_eq_zero {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    pLaplaceBeltrami (𝓡 N) (N : ℝ) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x = 0 := by
  have hne_open : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := isClosed_singleton.isOpen_compl
  have hev : pGradientField (𝓡 N) (N : ℝ) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin N) ↦
        (((-1 : ℝ) * ‖y‖ ^ (-(N : ℝ))) • y : TangentSpace (𝓡 N) y) := by
    filter_upwards [hne_open.mem_nhds hx] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [pGradientField_apply, norm_mgradient_neg_log_norm hy, mgradient_neg_log_norm_eq hy]
    change (‖y‖⁻¹) ^ ((N : ℝ) - 2) • (-(‖y‖ ^ (-2 : ℝ)) • y) = ((-1 : ℝ) * ‖y‖ ^ (-(N : ℝ))) • y
    rw [neg_smul, smul_neg, smul_smul, Real.inv_rpow hypos.le, ← Real.rpow_neg hypos.le,
      ← Real.rpow_add hypos, ← neg_smul]
    congr 1
    rw [show -((N : ℝ) - 2) + (-2 : ℝ) = -(N : ℝ) by ring]
    ring
  have hdiff_r : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ((-1 : ℝ) * ‖y‖ ^ (-(N : ℝ))) • y) x :=
    ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-(N : ℝ)) hx).const_mul (-1)).differentiableAt.smul
      differentiableAt_id
  have hdiff_l : DifferentiableAt ℝ
      (pGradientField (𝓡 N) (N : ℝ) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖)) x :=
    hdiff_r.congr_of_eventuallyEq hev
  rw [pLaplaceBeltrami_apply,
    divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hdiff_l,
    hev.fderiv_eq,
    ← divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N)) hdiff_r,
    divergence_radial_smul_eq (-1) (-(N : ℝ)) hx]
  ring

private theorem neg_log_norm_pos_of_mem_punctured_ball {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_sub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0})
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    0 < -Real.log ‖x‖ :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (hΩ_sub hx).2)
    (by simpa only [Metric.mem_ball, dist_zero_right] using (hΩ_sub hx).1))

/-- On any open `Ω ⊆ B_1(0) \ {0}`, the logarithmic weight `ρ(x) = -log ‖x‖` satisfies
`WeakSuperharmonicWeight` for `p = N` whenever `N - 1 + β ≠ 0` and `(α + β) / (N - 1 + β) ≤ 0`. -/
theorem weakSuperharmonicWeight_neg_log_norm {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}) {α β : ℝ}
    (hβ : (N : ℝ) - 1 + β ≠ 0) (h1 : (α + β) / ((N : ℝ) - 1 + β) ≤ 0) :
    WeakSuperharmonicWeight (𝓡 N) Ω (N : ℝ) α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖x‖) := by
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx ↦ (hΩ_sub hx).2
  have hρ_pos : ∀ x ∈ Ω, 0 < -Real.log ‖x‖ := fun x hx ↦
    neg_log_norm_pos_of_mem_punctured_ball hΩ_sub hx
  rw [weakSuperharmonicWeight_iff]
  intro ξ hξ hξ_nonneg
  rw [riemannianVolume_euclideanSpace]
  let X0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ ((-1 : ℝ) * ‖x‖ ^ (-(N : ℝ))) • x
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (-Real.log ‖x‖) ^ (-(N : ℝ) + 1 + α)
  let Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ g x • X0 x
  have hX0_cd : ContDiffOn ℝ 1 X0 Ω := fun x hx ↦
    ((contDiffAt_const.mul (contDiffAt_norm_rpow_ne_zero (-(N : ℝ)) (hne x hx))).smul
      contDiffAt_id).contDiffWithinAt
  have hg_cd : ContDiffOn ℝ 1 g Ω := fun x hx ↦
    ((contDiffAt_neg_log_norm (hne x hx)).rpow contDiffAt_const (hρ_pos x hx).ne').contDiffWithinAt
  have hZ_cd : ContDiffOn ℝ 1 Z Ω := hg_cd.smul hX0_cd
  have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
  have hlhs_eq : ∫ x in Ω, inner ℝ (mgradient (𝓡 N) ξ x)
        (pGradientField (𝓡 N) (N : ℝ) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) *
        (-Real.log ‖x‖) ^ (-(N : ℝ) + 1 + α) ∂volume =
      ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [inner_tangentSpace_vectorSpace, pGradientField_apply, norm_mgradient_neg_log_norm hx0,
      mgradient_neg_log_norm_eq hx0, mgradient_euclidean_eq_gradient]
    change inner ℝ (gradient ξ x) ((‖x‖⁻¹) ^ ((N : ℝ) - 2) • (-(‖x‖ ^ (-2 : ℝ)) • x)) * g x =
      inner ℝ (gradient ξ x) (g x • X0 x)
    have hvec : (‖x‖⁻¹) ^ ((N : ℝ) - 2) • (-(‖x‖ ^ (-2 : ℝ)) • x) = X0 x := by
      simp only [X0]
      rw [neg_smul, smul_neg, smul_smul, Real.inv_rpow hxpos.le, ← Real.rpow_neg hxpos.le,
        ← Real.rpow_add hxpos, ← neg_smul]
      congr 1; rw [show -((N : ℝ) - 2) + (-2 : ℝ) = -(N : ℝ) by ring]; ring
    rw [hvec, mul_comm]
    exact (real_inner_smul_right _ _ _).symm
  have hdivZ : ∀ x ∈ Ω, divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x =
      (-(N : ℝ) + 1 + α) * (‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) := by
    intro x hx
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hgd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) g x :=
      (contMDiffAt_iff_contDiffAt.mpr (hg_cd.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
        one_ne_zero
    let X0' : (y : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) y := fun y ↦ X0 y
    have hX0d : MDifferentiableAt (𝓡 N) (𝓡 N).tangent (T% X0') x := by
      have hpair : ContMDiffAt (𝓡 N) (𝓡 N).tangent 1 (fun y ↦ (y, X0 y)) x :=
        contMDiffAt_id.prodMk (contMDiffAt_iff_contDiffAt.mpr (hX0_cd.contDiffAt (hΩ.mem_nhds hx)))
      rw [chartedSpaceSelf_prod] at hpair
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp x
        hpair).mdifferentiableAt one_ne_zero
    have hdiv0 : divergence (𝓡 N) X0' x = 0 := by
      rw [show X0' = fun y ↦ (((-1 : ℝ) * ‖y‖ ^ (-(N : ℝ))) • y : TangentSpace (𝓡 N) y) from rfl,
        divergence_radial_smul_eq (-1) (-(N : ℝ)) hx0]
      ring
    have h1 := divergence_smul_eq_add_inner_mgradient (I := 𝓡 N) g X0' x hgd hX0d
    have hρd : MDifferentiableAt (𝓡 N) 𝓘(ℝ)
        (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x :=
      (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_neg_log_norm hx0)).mdifferentiableAt one_ne_zero
    have hgg : mgradient (𝓡 N) g x =
        ((-(N : ℝ) + 1 + α) * (-Real.log ‖x‖) ^ (-(N : ℝ) + α)) •
          mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x := by
      rw [show g = fun y ↦ (-Real.log ‖y‖) ^ (-(N : ℝ) + 1 + α) from rfl,
        mgradient_rpow_of_pos hρd (hρ_pos x hx) (-(N : ℝ) + 1 + α),
        show -(N : ℝ) + 1 + α - 1 = -(N : ℝ) + α by ring]
    have hZeq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (Z y : TangentSpace (𝓡 N) y)) = g • X0' := rfl
    rw [hZeq, h1, hdiv0, mul_zero, zero_add, hgg, real_inner_smul_left,
      inner_tangentSpace_vectorSpace, mgradient_neg_log_norm_eq hx0]
    change (-(N : ℝ) + 1 + α) * (-Real.log ‖x‖) ^ (-(N : ℝ) + α) *
        inner ℝ (-(‖x‖ ^ (-2 : ℝ)) • x) (((-1 : ℝ) * ‖x‖ ^ (-(N : ℝ))) • x) = _
    rw [neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖x‖ 2,
      show (2 : ℕ) = (2 : ℝ) by norm_num]
    have hnx : -(‖x‖ ^ (-2 : ℝ) * (-1 * ‖x‖ ^ (-(N : ℝ)) * ‖x‖ ^ (2 : ℝ))) =
        ‖x‖ ^ (-(N : ℝ)) := by
      calc -(‖x‖ ^ (-2 : ℝ) * (-1 * ‖x‖ ^ (-(N : ℝ)) * ‖x‖ ^ (2 : ℝ)))
          = (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (2 : ℝ)) * ‖x‖ ^ (-(N : ℝ)) := by ring
        _ = ‖x‖ ^ (-(N : ℝ)) := by rw [← Real.rpow_add hxpos]; norm_num
    rw [hnx, div_eq_mul_inv, ← Real.rpow_neg (hρ_pos x hx).le,
      show -((N : ℝ) - α) = -(N : ℝ) + α by ring]
    ring
  rw [hlhs_eq, hgreen, mul_neg, ← neg_mul, ← integral_const_mul]
  have hRHS_eq : ∫ x in Ω, -(1 / ((N : ℝ) - 1 + β)) *
        (ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) ∂volume =
      ∫ x in Ω, (((N : ℝ) - 1 - α) / ((N : ℝ) - 1 + β)) *
        ((‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [hdivZ x hx]; ring
  have hLHS_eq : ∫ x in Ω, (‖mgradient (𝓡 N)
        (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x‖ ^ (N : ℝ) /
        (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x ∂volume =
      ∫ x in Ω, (‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (hne x hx)
    rw [norm_mgradient_neg_log_norm (hne x hx), Real.inv_rpow hxpos.le, ← Real.rpow_neg hxpos.le]
  rw [hLHS_eq, hRHS_eq]
  have hint_base : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      (‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦
        (‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x) hξ
      (fun x hx ↦ ((continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr (hne x hx)))).div
        ((contDiffAt_neg_log_norm (hne x hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))
        (Real.rpow_pos_of_pos (hρ_pos x hx) _).ne').mul hξ.continuous.continuousAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hconst_le : 1 ≤ ((N : ℝ) - 1 - α) / ((N : ℝ) - 1 + β) := by
    have hsplit : ((N : ℝ) - 1 - α) / ((N : ℝ) - 1 + β) =
        1 - (α + β) / ((N : ℝ) - 1 + β) := by field_simp [hβ]; ring
    linarith
  refine MeasureTheory.setIntegral_mono_on hint_base (hint_base.const_mul _) hΩ.measurableSet
    fun x hx ↦ ?_
  have hnn : 0 ≤ (‖x‖ ^ (-(N : ℝ)) / (-Real.log ‖x‖) ^ ((N : ℝ) - α)) * ξ x :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (hρ_pos x hx).le _)) (hξ_nonneg x hx)
  nlinarith

/-- Pointwise differential inequality of Corollary 6 (`\label{cor3}`, `main.tex:278`, repaired
with `+`, `\log |x|`, and `\varphi^{N-1}`) implies `WeakRemainderSubsolution` for
`ρ(x) = -log ‖x‖` on any open `Ω ⊆ B_1(0) \ {0}`. -/
theorem weakRemainderSubsolution_neg_log_norm_of_pde (hN : 2 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}) {α β : ℝ}
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hXφ : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖gradient φ x‖ ^ ((N : ℝ) - 2) • gradient φ x) Ω)
    (hV_cont : ∀ x ∈ Ω, ContinuousAt V x)
    (hpde : ∀ x ∈ Ω,
      pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
        (((N : ℝ) - 1 + α + β) * ‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) *
          inner ℝ (gradient φ x) x +
        (V x / hardyConstantC (N : ℝ)) * φ x ^ ((N : ℝ) - 1) ≤ 0) :
    WeakRemainderSubsolution (𝓡 N) Ω (N : ℝ) α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖x‖) V φ := by
  have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx ↦ (hΩ_sub hx).2
  have hρ_pos : ∀ x ∈ Ω, 0 < -Real.log ‖x‖ := fun x hx ↦
    neg_log_norm_pos_of_mem_punctured_ball hΩ_sub hx
  have hlt1 : ∀ x ∈ Ω, ‖x‖ < 1 := fun x hx ↦ by
    simpa only [Metric.mem_ball, dist_zero_right] using (hΩ_sub hx).1
  rw [weakRemainderSubsolution_iff]
  intro ξ hξ hξ_nonneg
  rw [riemannianVolume_euclideanSpace]
  let Xφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ ‖gradient φ x‖ ^ ((N : ℝ) - 2) • gradient φ x
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α
  let Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ g x • Xφ x
  have hφ_rpow : ContDiffOn ℝ 1 (fun x ↦ φ x ^ (-(N : ℝ) + 1)) Ω := fun x hx ↦
    ((hφ.contDiffAt (hΩ.mem_nhds hx)).rpow contDiffAt_const (hφ_pos x hx).ne').contDiffWithinAt
  have hρ_rpow : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ (-Real.log ‖x‖) ^ α) Ω :=
    fun x hx ↦
      ((contDiffAt_neg_log_norm (hne x hx)).rpow contDiffAt_const
        (hρ_pos x hx).ne').contDiffWithinAt
  have hg_cd : ContDiffOn ℝ 1 g Ω := hφ_rpow.mul hρ_rpow
  have hZ_cd : ContDiffOn ℝ 1 Z Ω := hg_cd.smul hXφ
  have hgreen := greens_formula_euclidean_on_open hΩ hξ hZ_cd
  have hglhs : ∫ x in Ω, inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ x) (mgradient (𝓡 N) ξ x) *
        φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α ∂volume =
      ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
      mgradient_euclidean_eq_gradient]
    change inner ℝ (Xφ x) (gradient ξ x) * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α =
      inner ℝ (gradient ξ x) (g x • Xφ x)
    rw [real_inner_smul_right, real_inner_comm (Xφ x)]; simp only [g]; ring
  have hdivZ : ∀ x ∈ Ω, divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x =
      φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
        (α * ‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) *
          φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * inner ℝ (gradient φ x) x -
        ((N : ℝ) - 1) * ‖gradient φ x‖ ^ (N : ℝ) * (-Real.log ‖x‖) ^ α * φ x ^ (-(N : ℝ)) := by
    intro x hx
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlogneg : Real.log ‖x‖ < 0 := Real.log_neg hxpos (hlt1 x hx)
    have hgd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) g x :=
      (contMDiffAt_iff_contDiffAt.mpr (hg_cd.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
        one_ne_zero
    let Xφ' : (y : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) y := fun y ↦ Xφ y
    have hXd : MDifferentiableAt (𝓡 N) (𝓡 N).tangent (T% Xφ') x := by
      have hpair : ContMDiffAt (𝓡 N) (𝓡 N).tangent 1 (fun y ↦ (y, Xφ y)) x :=
        contMDiffAt_id.prodMk (contMDiffAt_iff_contDiffAt.mpr (hXφ.contDiffAt (hΩ.mem_nhds hx)))
      rw [chartedSpaceSelf_prod] at hpair
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp x
        hpair).mdifferentiableAt one_ne_zero
    have hdivX : divergence (𝓡 N) Xφ' x = pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x := by
      rw [pLaplaceBeltrami_apply]
      have hev : Xφ' = pGradientField (𝓡 N) (N : ℝ) φ :=
        funext fun y ↦ (pGradientField_euclidean_eq (N : ℝ) φ y).symm
      rw [hev]
    have h1 := divergence_smul_eq_add_inner_mgradient (I := 𝓡 N) g Xφ' x hgd hXd
    have hgrad_g : mgradient (𝓡 N) g x =
        ((-(N : ℝ) + 1) * φ x ^ (-(N : ℝ)) * (-Real.log ‖x‖) ^ α) • mgradient (𝓡 N) φ x +
          (φ x ^ (-(N : ℝ) + 1) * (α * (-Real.log ‖x‖) ^ (α - 1))) •
            mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x := by
      have hφ1d : MDifferentiableAt (𝓡 N) 𝓘(ℝ) φ x :=
        (contMDiffAt_iff_contDiffAt.mpr (hφ.contDiffAt (hΩ.mem_nhds hx))).mdifferentiableAt
          one_ne_zero
      have hρ1d : MDifferentiableAt (𝓡 N) 𝓘(ℝ)
          (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x :=
        (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_neg_log_norm hx0)).mdifferentiableAt
          one_ne_zero
      have hmul := mgradient_mul_apply (I := 𝓡 N)
        (mdifferentiableAt_rpow_of_pos hφ1d (hφ_pos x hx) (-(N : ℝ) + 1))
        (mdifferentiableAt_rpow_of_pos hρ1d (hρ_pos x hx) α)
      rw [mgradient_rpow_of_pos hφ1d (hφ_pos x hx) (-(N : ℝ) + 1),
        mgradient_rpow_of_pos hρ1d (hρ_pos x hx) α,
        show -(N : ℝ) + 1 - 1 = -(N : ℝ) by ring, smul_smul, smul_smul] at hmul
      simpa only [g, add_comm, mul_comm, mul_assoc, mul_left_comm] using hmul
    have hZ_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (Z y : TangentSpace (𝓡 N) y)) = g • Xφ' := rfl
    rw [hZ_eq, h1, hdivX, hgrad_g, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hself : inner ℝ (mgradient (𝓡 N) φ x) (Xφ' x) = ‖gradient φ x‖ ^ (N : ℝ) := by
      have heq : Xφ' x = pGradientField (𝓡 N) (N : ℝ) φ x :=
        (pGradientField_euclidean_eq (N : ℝ) φ x).symm
      rw [heq, inner_self_pGradientField (𝓡 N) hp φ x, norm_mgradient_euclidean]
    have hcross : inner ℝ
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) (Xφ' x) =
        -(‖x‖ ^ (-2 : ℝ)) * ‖gradient φ x‖ ^ ((N : ℝ) - 2) * inner ℝ (gradient φ x) x := by
      rw [inner_tangentSpace_vectorSpace, mgradient_neg_log_norm_eq hx0]
      change inner ℝ (-(‖x‖ ^ (-2 : ℝ)) • x) (‖gradient φ x‖ ^ ((N : ℝ) - 2) • gradient φ x) = _
      rw [neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm x (gradient φ x)]
      ring
    have hfac : (-Real.log ‖x‖) ^ (α - 1) * (-(‖x‖ ^ (-2 : ℝ))) =
        (-Real.log ‖x‖) ^ α / (‖x‖ ^ 2 * Real.log ‖x‖) := by
      have h1 : (-Real.log ‖x‖) ^ (α - 1) = (-Real.log ‖x‖) ^ α / (-Real.log ‖x‖) := by
        rw [Real.rpow_sub (hρ_pos x hx), Real.rpow_one]
      have h2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast ‖x‖ 2, show (2 : ℕ) = (2 : ℝ) by norm_num]
      rw [h1, h2]
      have hln : Real.log ‖x‖ ≠ 0 := hlogneg.ne
      have hnx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
      field_simp [hln, hnx2]
    rw [hself, hcross]
    simp only [g]
    calc φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
          ((-(N : ℝ) + 1) * φ x ^ (-(N : ℝ)) * (-Real.log ‖x‖) ^ α * ‖gradient φ x‖ ^ (N : ℝ) +
            φ x ^ (-(N : ℝ) + 1) * (α * (-Real.log ‖x‖) ^ (α - 1)) *
              (-(‖x‖ ^ (-2 : ℝ)) * ‖gradient φ x‖ ^ ((N : ℝ) - 2) * inner ℝ (gradient φ x) x))
        = φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
            α * ‖gradient φ x‖ ^ ((N : ℝ) - 2) *
              ((-Real.log ‖x‖) ^ (α - 1) * (-(‖x‖ ^ (-2 : ℝ)))) *
              φ x ^ (-(N : ℝ) + 1) * inner ℝ (gradient φ x) x -
            ((N : ℝ) - 1) * ‖gradient φ x‖ ^ (N : ℝ) * (-Real.log ‖x‖) ^ α *
              φ x ^ (-(N : ℝ)) := by ring
      _ = _ := by rw [hfac]; ring
  rw [hglhs, hgreen]
  have hdivZ_cont : ContinuousOn
      (fun x ↦ divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) Ω := by
    intro x hx
    let trCLM : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))).comp (ContinuousLinearMap.coeLM ℝ)
    have hev : (fun y ↦ divergence (𝓡 N) (fun z ↦ (Z z : TangentSpace (𝓡 N) z)) y) =ᶠ[𝓝 x]
        fun y ↦ trCLM (fderiv ℝ Z y) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N))
        ((hZ_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero)
    exact (ContinuousAt.congr
      ((LinearMap.continuous_of_finiteDimensional trCLM).continuousAt.comp
        ((hZ_cd.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero))
      hev.symm).continuousWithinAt
  have hint0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      V x / hardyConstantC (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦
        V x / hardyConstantC (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α) hξ
      (fun x hx ↦ (((hV_cont x hx).div_const _).mul hξ.continuous.continuousAt).mul
        ((hρ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint1 : IntegrableOn (fun x ↦ -(ξ x *
      divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x)) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) hξ
      (fun x hx ↦ hξ.continuous.continuousAt.mul (hdivZ_cont.continuousAt (hΩ.mem_nhds hx)))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).neg
    rwa [riemannianVolume_euclideanSpace] at h
  have hint2 : IntegrableOn (fun x ↦ ((N : ℝ) - 1) * (‖mgradient (𝓡 N) φ x‖ ^ (N : ℝ) * ξ x *
      (-Real.log ‖x‖) ^ α * φ x ^ (-(N : ℝ)))) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ ‖mgradient (𝓡 N) φ x‖ ^ (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α *
        φ x ^ (-(N : ℝ))) hξ
      (fun x hx ↦ by
        have hgm : ContinuousAt (fun y ↦ ‖mgradient (𝓡 N) φ y‖) x := by
          have hev : (fun y ↦ ‖mgradient (𝓡 N) φ y‖) = fun y ↦ ‖gradient φ y‖ :=
            funext fun y ↦ norm_mgradient_euclidean φ y
          rw [hev]
          have hf1 := ((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)
          exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            continuous_id).continuousAt.comp hf1 |>.norm
        exact (((hgm.rpow_const (Or.inr (by positivity))).mul hξ.continuous.continuousAt).mul
          (hρ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt).mul
          (((hφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt).rpow_const
            (Or.inl (hφ_pos x hx).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).const_mul ((N : ℝ) - 1)
    rwa [riemannianVolume_euclideanSpace] at h
  have hint3 : IntegrableOn (fun x ↦ ((N : ℝ) - 1 + β) *
      (inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) *
        ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ (-1 + α))) Ω volume := by
    have h := (integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x ↦ inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) *
        ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ (-1 + α)) hξ
      (fun x hx ↦ by
        have hX_cont : ContinuousAt Xφ x := (hXφ.contDiffAt (hΩ.mem_nhds hx)).continuousAt
        have hρg_cont : ContinuousAt
            (fun y : EuclideanSpace ℝ (Fin N) ↦ -(‖y‖ ^ (-2 : ℝ)) • y) x :=
          ((continuous_norm.continuousAt.rpow_const
            (Or.inl (norm_ne_zero_iff.mpr (hne x hx)))).neg).smul continuousAt_id
        have hev_in : (fun y ↦ inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ y)
            (mgradient (𝓡 N) (fun z : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖z‖) y)) =ᶠ[𝓝 x]
            fun y ↦ inner ℝ (Xφ y) (-(‖y‖ ^ (-2 : ℝ)) • y) := by
          filter_upwards [hΩ.mem_nhds hx] with y hy
          rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq,
            mgradient_neg_log_norm_eq (hne y hy)]; rfl
        exact ((((hX_cont.inner hρg_cont).congr hev_in.symm).mul hξ.continuous.continuousAt).mul
          ((hφ_rpow.contDiffAt (hΩ.mem_nhds hx)).continuousAt)).mul
          ((contDiffAt_neg_log_norm (hne x hx)).continuousAt.rpow_const
            (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])).const_mul ((N : ℝ) - 1 + β)
    rwa [riemannianVolume_euclideanSpace] at h
  have hint12 : IntegrableOn (fun x ↦ -(ξ x *
      divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x) -
      ((N : ℝ) - 1) * (‖mgradient (𝓡 N) φ x‖ ^ (N : ℝ) * ξ x *
        (-Real.log ‖x‖) ^ α * φ x ^ (-(N : ℝ)))) Ω volume :=
    hint1.sub hint2
  rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
  refine MeasureTheory.setIntegral_mono_on hint0 (hint12.sub hint3) hΩ.measurableSet fun x hx ↦ ?_
  have hx0 := hne x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlogneg : Real.log ‖x‖ < 0 := Real.log_neg hxpos (hlt1 x hx)
  have hscale : 0 ≤ ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α :=
    mul_nonneg (mul_nonneg (hξ_nonneg x hx) (Real.rpow_nonneg (hφ_pos x hx).le _))
      (Real.rpow_nonneg (hρ_pos x hx).le α)
  have hineq := mul_nonpos_of_nonneg_of_nonpos hscale (hpde x hx)
  have hφ1 : φ x ^ (-(N : ℝ) + 1) * φ x ^ ((N : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add (hφ_pos x hx), show -(N : ℝ) + 1 + ((N : ℝ) - 1) = 0 by ring,
      Real.rpow_zero]
  have hcross : inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ x)
      (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) *
      (-Real.log ‖x‖) ^ (-1 + α) =
      (‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) * (-Real.log ‖x‖) ^ α *
        inner ℝ (gradient φ x) x := by
    rw [inner_tangentSpace_vectorSpace, pGradientField_euclidean_eq, mgradient_neg_log_norm_eq hx0]
    change inner ℝ (‖gradient φ x‖ ^ ((N : ℝ) - 2) • gradient φ x) (-(‖x‖ ^ (-2 : ℝ)) • x) *
      (-Real.log ‖x‖) ^ (-1 + α) = _
    rw [neg_smul, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    have hfac : -(‖x‖ ^ (-2 : ℝ)) * (-Real.log ‖x‖) ^ (-1 + α) =
        (-Real.log ‖x‖) ^ α / (‖x‖ ^ 2 * Real.log ‖x‖) := by
      have h1 : (-Real.log ‖x‖) ^ (-1 + α) = (-Real.log ‖x‖) ^ α / (-Real.log ‖x‖) := by
        rw [show (-1 : ℝ) + α = α - 1 by ring, Real.rpow_sub (hρ_pos x hx), Real.rpow_one]
      have h2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast ‖x‖ 2, show (2 : ℕ) = (2 : ℝ) by norm_num]
      rw [h1, h2]
      have hln : Real.log ‖x‖ ≠ 0 := hlogneg.ne
      have hnx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
      field_simp [hln, hnx2]
    calc -(‖gradient φ x‖ ^ ((N : ℝ) - 2) * (‖x‖ ^ (-2 : ℝ) * inner ℝ (gradient φ x) x)) *
          (-Real.log ‖x‖) ^ (-1 + α)
        = (-(‖x‖ ^ (-2 : ℝ)) * (-Real.log ‖x‖) ^ (-1 + α)) *
            ‖gradient φ x‖ ^ ((N : ℝ) - 2) * inner ℝ (gradient φ x) x := by ring
      _ = _ := by rw [hfac]; ring
  rw [hdivZ x hx, norm_mgradient_euclidean]
  have hterm3 : ((N : ℝ) - 1 + β) * (inner ℝ (pGradientField (𝓡 N) (N : ℝ) φ x)
        (mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x) *
        ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ (-1 + α)) =
      ((N : ℝ) - 1 + β) * (‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) *
        ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * inner ℝ (gradient φ x) x := by
    have h1 := congrArg (fun t ↦ ((N : ℝ) - 1 + β) * (ξ x * φ x ^ (-(N : ℝ) + 1)) * t) hcross
    linarith
  rw [hterm3]
  have hVterm : V x / hardyConstantC (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α =
      ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α *
        ((V x / hardyConstantC (N : ℝ)) * φ x ^ ((N : ℝ) - 1)) := by
    calc V x / hardyConstantC (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α
        = V x / hardyConstantC (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α *
            (φ x ^ (-(N : ℝ) + 1) * φ x ^ ((N : ℝ) - 1)) := by rw [hφ1, mul_one]
      _ = _ := by ring
  rw [hVterm]
  have hdiff : -(ξ x * (φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α *
            pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
          α * ‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖) *
            φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * inner ℝ (gradient φ x) x -
          ((N : ℝ) - 1) * ‖gradient φ x‖ ^ (N : ℝ) * (-Real.log ‖x‖) ^ α * φ x ^ (-(N : ℝ)))) -
        ((N : ℝ) - 1) * (‖gradient φ x‖ ^ (N : ℝ) * ξ x * (-Real.log ‖x‖) ^ α * φ x ^ (-(N : ℝ))) -
        ((N : ℝ) - 1 + β) * (‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) *
          ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α * inner ℝ (gradient φ x) x -
        ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α *
          (V x / hardyConstantC (N : ℝ) * φ x ^ ((N : ℝ) - 1)) =
      -(ξ x * φ x ^ (-(N : ℝ) + 1) * (-Real.log ‖x‖) ^ α *
        (pLaplaceBeltrami (𝓡 N) (N : ℝ) φ x +
          (((N : ℝ) - 1 + α + β) * ‖gradient φ x‖ ^ ((N : ℝ) - 2) / (‖x‖ ^ 2 * Real.log ‖x‖)) *
            inner ℝ (gradient φ x) x +
          V x / hardyConstantC (N : ℝ) * φ x ^ ((N : ℝ) - 1))) := by ring
  linarith

/-- **Corollary 6 on punctured domains** (`\label{cor3}`, `main.tex:271-285`): critical
logarithmic improved Hardy inequality for `p = N ≥ 2` on any open `Ω ⊆ B_1(0) \ {0}` and
`u ∈ C_c^1(Ω)`. -/
theorem corollary5_critical_punctured_cc1 (hN : 2 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0})
    {α β : ℝ} (hβ : (N : ℝ) - 1 + β ≠ 0) (h1 : (α + β) / ((N : ℝ) - 1 + β) ≤ 0)
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hode : WeakRemainderSubsolution (𝓡 N) Ω (N : ℝ) α β
      (fun x : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖x‖) V φ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsCc1On (𝓡 N) Ω u) :
    (|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ) *
        ∫ x in Ω, |u x| ^ (N : ℝ) / (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α)) ∂volume +
      ∫ x in Ω, V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α ∂volume := by
  have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hnotlt : ¬ (N : ℝ) < 2 := not_lt.mpr (by exact_mod_cast hN)
  have hne : ∀ x ∈ Ω, x ≠ 0 := fun x hx ↦ (hΩ_sub hx).2
  have hρ_pos : ∀ x ∈ Ω, 0 < -Real.log ‖x‖ := fun x hx ↦
    neg_log_norm_pos_of_mem_punctured_ball hΩ_sub hx
  have hlt1 : ∀ x ∈ Ω, ‖x‖ < 1 := fun x hx ↦ by
    simpa only [Metric.mem_ball, dist_zero_right] using (hΩ_sub hx).1
  have hρ_md : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1
      (fun x : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖x‖) Ω :=
    contMDiffOn_iff_contDiffOn.mpr fun x hx ↦ (contDiffAt_neg_log_norm (hne x hx)).contDiffWithinAt
  have hφ_md : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 φ Ω := contMDiffOn_iff_contDiffOn.mpr hφ
  have hsup := weakSuperharmonicWeight_neg_log_norm hΩ hΩ_sub hβ h1
  have hthm := theorem2_improved_hardy_cc1 (I := 𝓡 N) hΩ hp hρ_md hρ_pos hφ_md hφ_pos
    hsup (fun hlt ↦ (hnotlt hlt).elim) hode hu
  rw [riemannianVolume_euclideanSpace] at hthm
  have hlhs : ∫ x in Ω, ‖mgradient (𝓡 N) u x‖ ^ (N : ℝ) * (-Real.log ‖x‖) ^ α ∂volume =
      ∫ x in Ω, ‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [norm_mgradient_euclidean,
      abs_of_neg (Real.log_neg (norm_pos_iff.mpr (hne x hx)) (hlt1 x hx))]
  have hrem : ∫ x in Ω, V x * |u x| ^ (N : ℝ) * (-Real.log ‖x‖) ^ α ∂volume =
      ∫ x in Ω, V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α ∂volume := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [abs_of_neg (Real.log_neg (norm_pos_iff.mpr (hne x hx)) (hlt1 x hx))]
  have hhardy : hardyBestCoeff (N : ℝ) β *
        ∫ x in Ω, (|u x| ^ (N : ℝ) *
          ‖mgradient (𝓡 N) (fun y : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖y‖) x‖ ^ (N : ℝ) /
          |-Real.log ‖x‖| ^ (N : ℝ)) * (-Real.log ‖x‖) ^ α ∂volume =
      (|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ) *
        ∫ x in Ω, |u x| ^ (N : ℝ) / (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α)) ∂volume := by
    rw [hardyBestCoeff_def]
    congr 1
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hx0 := hne x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlogneg : Real.log ‖x‖ < 0 := Real.log_neg hxpos (hlt1 x hx)
    have hρx := hρ_pos x hx
    rw [norm_mgradient_neg_log_norm hx0, Real.inv_rpow hxpos.le,
      abs_of_pos hρx, abs_of_neg hlogneg,
      Real.rpow_sub hρx]
    have h1 : (-Real.log ‖x‖) ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρx _).ne'
    have h2 : (-Real.log ‖x‖) ^ α ≠ 0 := (Real.rpow_pos_of_pos hρx _).ne'
    have h3 : ‖x‖ ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
    field_simp [h1, h2, h3]
  rw [hlhs, hrem, hhardy] at hthm
  exact hthm

/-- **Corollary 6 on the full unit ball** (`\label{cor3}`, `main.tex:271-285`): critical
logarithmic improved Hardy inequality on `B_1(0) ⊂ ℝ^N` (`N ≥ 2`) under the sharp integrability
condition `α < N - 1` (needed for `|\log |x||^α` to cancel the logarithmic capacity at the origin;
see `README.md#formalization-notes`), proved via a dyadic-shell logarithmic cutoff approximation. -/
theorem corollary5_critical_ball_cc1 (hN : 2 ≤ N) {α β : ℝ}
    (hβ : (N : ℝ) - 1 + β ≠ 0) (h1 : (α + β) / ((N : ℝ) - 1 + β) ≤ 0)
    (hα : α < (N : ℝ) - 1)
    {V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}, 0 ≤ V x)
    (hV_cont : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}, ContinuousAt V x)
    (hφ : ContDiffOn ℝ 1 φ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}))
    (hφ_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0}, 0 < φ x)
    (hode : WeakRemainderSubsolution (𝓡 N) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0})
      (N : ℝ) α β (fun x : EuclideanSpace ℝ (Fin N) ↦ -Real.log ‖x‖) V φ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsCc1On (𝓡 N) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) u) :
    ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ENNReal.ofReal (|u x| ^ (N : ℝ) /
            (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ENNReal.ofReal (V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ENNReal.ofReal (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := by
  have hNonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  set Ω₀ : Set (EuclideanSpace ℝ (Fin N)) := Ω \ {0}
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff isClosed_singleton
  have hp0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsing_null : (volume : Measure (EuclideanSpace ℝ (Fin N))) {0} = 0 := by simp
  have hdiff_ae : (volume.restrict Ω₀) = (volume.restrict Ω) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
      measure_mono_null (fun x hx ↦ by by_contra hx0; exact hx.2 ⟨hx.1, hx0⟩) hsing_null⟩
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hf_cd : ContDiff ℝ 1 f := f.contDiff (n := (1 : ℕ∞))
  let K : ℕ → ℕ := fun n ↦ n + 1
  have hK_pos : ∀ n, (0 : ℝ) < (K n : ℝ) := fun n ↦ by positivity
  let χ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    if x = 0 then 0 else f ((-Real.log ‖x‖) / (K n : ℝ))
  let u_n : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ χ n x * u x
  have hu_cd : ContDiff ℝ 1 u := ((isCc1On_euclidean_iff Ω u).1 hu).1
  have hu_cs : HasCompactSupport u := ((isCc1On_euclidean_iff Ω u).1 hu).2.1
  have hu_ts : tsupport u ⊆ Ω := ((isCc1On_euclidean_iff Ω u).1 hu).2.2
  have hχ_zero_ball : ∀ n, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N))
      (Real.exp (-2 * (K n : ℝ))), χ n x = 0 := by
    intro n x hx
    by_cases hx0 : x = 0
    · simp [χ, hx0]
    · simp only [χ, hx0, ↓reduceIte]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlt : ‖x‖ < Real.exp (-2 * (K n : ℝ)) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hlog : Real.log ‖x‖ < -2 * (K n : ℝ) := by
        rw [← Real.log_exp (-2 * (K n : ℝ))]
        exact Real.log_lt_log hxpos hlt
      have hge2 : 2 ≤ (-Real.log ‖x‖) / (K n : ℝ) := by
        rw [le_div_iff₀ (hK_pos n)]; linarith
      have hnot : (-Real.log ‖x‖) / (K n : ℝ) ∉ Function.support f := by
        rw [f.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
        exact le_trans hge2 (le_abs_self _)
      exact Function.notMem_support.mp hnot
  have hχ_one_annulus : ∀ n, ∀ x : EuclideanSpace ℝ (Fin N),
      Real.exp (-(K n : ℝ)) ≤ ‖x‖ → ‖x‖ ≤ 1 → χ n x = 1 := by
    intro n x hlo hhi
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hlo
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
    simp only [χ, hx0, ↓reduceIte]
    have hlog_ge : -(K n : ℝ) ≤ Real.log ‖x‖ := by
      rw [← Real.log_exp (-(K n : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) hlo
    have hlog_le : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hxpos.le hhi
    have hmem : (-Real.log ‖x‖) / (K n : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (by linarith) (hK_pos n).le), div_le_one (hK_pos n)]
      linarith
    exact f.one_of_mem_closedBall hmem
  have hχ_cd : ∀ n, ContDiff ℝ 1 (χ n) := fun n ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hev : χ n =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (Real.exp_pos _)))
          (hχ_zero_ball n)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
        isClosed_singleton.isOpen_compl
      have hev : χ n =ᶠ[𝓝 x] fun y ↦ f ((-Real.log ‖y‖) / (K n : ℝ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx0) fun y hy ↦ by
          simp [χ, Set.mem_compl_singleton_iff.mp hy]
      have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
          f ((-Real.log ‖y‖) / (K n : ℝ))) x :=
        hf_cd.contDiffAt.comp x ((contDiffAt_neg_log_norm hx0).div_const (K n : ℝ))
      exact h1.congr_of_eventuallyEq hev
  have hun_cc1 : ∀ n, IsCc1On (𝓡 N) Ω₀ (u_n n) := by
    intro n
    rw [isCc1On_euclidean_iff]
    have hts : tsupport (u_n n) ⊆ Ω₀ := by
      have hsub : Function.support (u_n n) ⊆
          tsupport u ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin N))
            (Real.exp (-2 * (K n : ℝ))))ᶜ := by
        intro x hx
        refine ⟨subset_tsupport u (fun hu0 ↦ hx (by simp [u_n, hu0])), fun hball ↦ hx ?_⟩
        simp only [u_n, hχ_zero_ball n x hball, zero_mul]
      have hcl := closure_minimal hsub
        ((isClosed_tsupport u).inter (isClosed_compl_iff.mpr Metric.isOpen_ball))
      intro x hx
      rcases hcl hx with ⟨hxu, hxnot⟩
      refine ⟨hu_ts hxu, fun hx0 ↦ hxnot ?_⟩
      rw [hx0]; exact Metric.mem_ball_self (Real.exp_pos _)
    exact ⟨(hχ_cd n).mul hu_cd, hu_cs.mul_left, hts⟩
  have hu_pt : ∀ x ∈ Ω₀, Tendsto (fun n ↦ u_n n x) atTop (𝓝 (u x)) := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlt1 : ‖x‖ < 1 := by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-Real.log ‖x‖)) fun n hn ↦ ?_
    have hlo : Real.exp (-(K n : ℝ)) ≤ ‖x‖ := by
      have hle : -Real.log ‖x‖ ≤ (K n : ℝ) := by
        calc -Real.log ‖x‖ ≤ (Nat.ceil (-Real.log ‖x‖) : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (K n : ℝ) := by simp only [K]; push_cast; linarith
      rw [← Real.exp_log hxpos]
      exact Real.exp_le_exp.mpr (by linarith)
    simp only [u_n, hχ_one_annulus n x hlo hlt1.le, one_mul]
  obtain ⟨Mu, hMu_nonneg, hMu⟩ : ∃ Mu ≥ 0, ∀ x, |u x| ≤ Mu := by
    obtain ⟨C, hC⟩ := hu_cs.exists_bound_of_continuous hu_cd.continuous
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  obtain ⟨Mg, hMg_nonneg, hMg⟩ : ∃ Mg ≥ 0, ∀ x, ‖gradient u x‖ ≤ Mg := by
    have hgrad_cs : HasCompactSupport (gradient u) := by
      refine hu_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_)
        (isClosed_tsupport u))
      by_contra hnot
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport u).isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
      have h0g : gradient u x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      exact hx h0g
    obtain ⟨C, hC⟩ := hgrad_cs.exists_bound_of_continuous (hu_cd.continuous_gradient one_ne_zero)
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  obtain ⟨Mf, hMf_nonneg, hMf⟩ : ∃ Mf ≥ 0, ∀ t : ℝ, |deriv f t| ≤ Mf := by
    have hd_cs : HasCompactSupport (deriv f) := by
      refine f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun t ht ↦ ?_) (isClosed_tsupport f))
      by_contra hnot
      have hev : (f : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hnot) fun s hs ↦
        image_eq_zero_of_notMem_tsupport hs
      have h0d : deriv f t = 0 := by rw [hev.deriv_eq, deriv_const]
      exact ht h0d
    obtain ⟨C, hC⟩ := hd_cs.exists_bound_of_continuous (hf_cd.continuous_deriv le_rfl)
    exact ⟨max C 0, le_max_right _ _, fun t ↦ (hC t).trans (le_max_left _ _)⟩
  set C_grad : ℝ := Mg + Mu * Mf
  have hC_grad_nonneg : 0 ≤ C_grad := by positivity
  set C_wt : ℝ := max 1 ((2 : ℝ) ^ α)
  have hC_wt_nonneg : 0 ≤ C_wt := le_trans zero_le_one (le_max_left _ _)
  set C_err : ℝ := C_grad ^ (N : ℝ) * C_wt * Real.exp (N : ℝ)
  have hC_err_nonneg : 0 ≤ C_err := by positivity
  let err : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (C_err * (K n : ℝ) ^ (α + 1 - (N : ℝ))) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hexp_pos : 0 < (N : ℝ) - 1 - α := by linarith
    have hK_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpow_tend : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ ((N : ℝ) - 1 - α))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hK_inv
    have hpow_eq : (fun n : ℕ ↦ (K n : ℝ) ^ (α + 1 - (N : ℝ))) =
        fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ ((N : ℝ) - 1 - α) := by
      ext n
      have hKn : (K n : ℝ) = (n : ℝ) + 1 := by simp [K]
      rw [hKn, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    have hmul_tend : Tendsto (fun n ↦ C_err * (K n : ℝ) ^ (α + 1 - (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hpow_tend.congr fun n ↦ (congrFun hpow_eq n).symm).const_mul C_err
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (C_err * (K n : ℝ) ^ (α + 1 - (N : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hmul_tend
    simpa only [err, zero_mul] using
      ENNReal.Tendsto.mul_const hofReal (Or.inr measure_ball_lt_top.ne)
  have hint_rem : ∀ n, IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) Ω₀ volume := fun n ↦ by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
      (F := fun x : EuclideanSpace ℝ (Fin N) ↦ V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α)
      (hun_cc1 n)
      (fun x hx ↦ ((hV_cont x hx).mul
        ((hun_cc1 n).continuous.abs.continuousAt.rpow_const (Or.inr hp0.le))).mul
        ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hx.2)).abs.rpow_const
          (Or.inl (abs_ne_zero.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
            (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)).ne))))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne'])
    rwa [riemannianVolume_euclideanSpace] at h
  have hstep : ∀ n,
      ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
          ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
            (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
        ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume +
        err n := by
    intro n
    have hcc := corollary5_critical_punctured_cc1 hN hΩ₀ Subset.rfl hβ h1 hφ hφ_pos hode
      (hun_cc1 n)
    have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) Ω₀ volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
        (F := fun x : EuclideanSpace ℝ (Fin N) ↦
          ‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) (hun_cc1 n)
        (fun x hx ↦ ((((isCc1On_euclidean_iff Ω₀ (u_n n)).1 (hun_cc1 n)).1.continuous_gradient
          one_ne_zero).continuousAt.norm.rpow_const (Or.inr hp0.le)).mul
          ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hx.2)).abs.rpow_const
            (Or.inl (abs_ne_zero.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
              (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)).ne))))
        (fun x hx ↦ by
          have hev : u_n n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            ((isClosed_tsupport (u_n n)).isOpen_compl.mem_nhds hx) fun y hy ↦
            image_eq_zero_of_notMem_tsupport hy
          have h0g : gradient (u_n n) x = 0 := by
            rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
          simp [h0g, Real.zero_rpow hp0.ne'])
      rwa [riemannianVolume_euclideanSpace] at h
    have hint_hardy : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        |u_n n x| ^ (N : ℝ) / (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) Ω₀ volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N)
        (F := fun x : EuclideanSpace ℝ (Fin N) ↦
          |u_n n x| ^ (N : ℝ) / (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) (hun_cc1 n)
        (fun x hx ↦ ((hun_cc1 n).continuous.abs.continuousAt.rpow_const (Or.inr hp0.le)).div
          ((continuous_norm.continuousAt.rpow_const (Or.inr hp0.le)).mul
            ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hx.2)).abs.rpow_const
              (Or.inl (abs_ne_zero.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
                (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)).ne))))
          (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.2) _)
            (Real.rpow_pos_of_pos (abs_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
              (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)).ne) _)).ne')
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne'])
      rwa [riemannianVolume_euclideanSpace] at h
    have hnn_lhs : 0 ≤ᵐ[volume.restrict Ω₀]
        fun x ↦ ‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hnn_hardy : 0 ≤ᵐ[volume.restrict Ω₀]
        fun x ↦ |u_n n x| ^ (N : ℝ) / (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α)) :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x _ ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
    have hnn_rem : 0 ≤ᵐ[volume.restrict Ω₀]
        fun x ↦ V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α :=
      (ae_restrict_iff' hΩ₀.measurableSet).2 (Eventually.of_forall fun x hx ↦
        mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
    have hlint_cc :
        ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
              (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
          ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
        ∫⁻ x in Ω₀, ENNReal.ofReal
        (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_hardy hnn_hardy,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_rem n) hnn_rem,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hp0.le) _),
        ← ENNReal.ofReal_add
          (mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hp0.le) _)
            (setIntegral_nonneg hΩ₀.measurableSet fun x _ ↦
              div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                  (Real.rpow_nonneg (abs_nonneg _) _))))
          (setIntegral_nonneg hΩ₀.measurableSet fun x hx ↦
            mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) _))
              (Real.rpow_nonneg (abs_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal hcc
    refine hlint_cc.trans ?_
    set B : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (Real.exp (-(K n : ℝ)))
    have hsplit : ∫⁻ x in Ω₀, ENNReal.ofReal
          (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume =
        ∫⁻ x in Ω₀ ∩ Bᶜ, ENNReal.ofReal
          (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume +
        ∫⁻ x in Ω₀ ∩ B, ENNReal.ofReal
          (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := by
      rw [← lintegral_union (hΩ₀.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
          (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_left),
        union_comm, inter_union_compl]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · have hout : ∀ x ∈ Ω₀ ∩ Bᶜ, gradient (u_n n) x = gradient u x := by
        intro x hx
        have hopen : IsOpen (Ω₀ ∩ Bᶜ) := hΩ₀.inter Metric.isClosed_closedBall.isOpen_compl
        have hev : u_n n =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by
          have hgt : Real.exp (-(K n : ℝ)) < ‖y‖ := by
            simpa only [B, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hy.2
          have hlt1 : ‖y‖ < 1 := by
            simpa only [Ω, Metric.mem_ball, dist_zero_right] using hy.1.1
          simp only [u_n, hχ_one_annulus n y hgt.le hlt1.le, one_mul]
        rw [gradient, gradient, hev.fderiv_eq]
      rw [setLIntegral_congr_fun (hΩ₀.measurableSet.inter
        Metric.isClosed_closedBall.isOpen_compl.measurableSet) fun x hx ↦ by rw [hout x hx]]
      exact lintegral_mono_set inter_subset_left
    · -- Cover the transition region by `K n` dyadic shells `e^{-(k+1)} ≤ ‖x‖ ≤ e^{-k}`
      let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦
        Metric.closedBall 0 (Real.exp (-(k : ℝ))) \
          Metric.ball 0 (Real.exp (-((k + 1 : ℕ) : ℝ)))
      have hB_in : ∀ x ∈ Ω₀ ∩ B,
          ‖x‖ < Real.exp (-2 * (K n : ℝ)) ∨
          ∃ k ∈ Finset.Ico (K n) (2 * K n), x ∈ S k := by
        intro x hx
        by_cases hlt : ‖x‖ < Real.exp (-2 * (K n : ℝ))
        · exact Or.inl hlt
        · push Not at hlt
          right
          have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.1.2
          have hle_hi : ‖x‖ ≤ Real.exp (-(K n : ℝ)) := by
            simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx.2
          have hlog_ge : -2 * (K n : ℝ) ≤ Real.log ‖x‖ := by
            rw [← Real.log_exp (-2 * (K n : ℝ))]
            exact Real.log_le_log (Real.exp_pos _) hlt
          have hlog_le : Real.log ‖x‖ ≤ -(K n : ℝ) := by
            rw [← Real.log_exp (-(K n : ℝ))]
            exact Real.log_le_log hxpos hle_hi
          let m : ℕ := min (Nat.floor (-Real.log ‖x‖)) (2 * K n - 1)
          have hm_mem : m ∈ Finset.Ico (K n) (2 * K n) := by
            rw [Finset.mem_Ico]
            have hK1 : 1 ≤ K n := Nat.succ_le_succ (Nat.zero_le _)
            have hfl_ge : K n ≤ Nat.floor (-Real.log ‖x‖) :=
              Nat.le_floor (by linarith)
            exact ⟨le_min hfl_ge (by omega), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
          refine ⟨m, hm_mem, ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, ← Real.exp_log hxpos]
            refine Real.exp_le_exp.mpr ?_
            have hm_le : (m : ℝ) ≤ -Real.log ‖x‖ := by
              calc (m : ℝ) ≤ (Nat.floor (-Real.log ‖x‖) : ℝ) := by
                    exact_mod_cast min_le_left _ _
                _ ≤ -Real.log ‖x‖ := Nat.floor_le (by linarith)
            linarith
          · rw [Metric.mem_ball, dist_zero_right, not_lt, ← Real.exp_log hxpos]
            refine Real.exp_le_exp.mpr ?_
            by_cases hcap : Nat.floor (-Real.log ‖x‖) ≤ 2 * K n - 1
            · have hm_eq : m = Nat.floor (-Real.log ‖x‖) := min_eq_left hcap
              have hlt_fl : -Real.log ‖x‖ < (m : ℝ) + 1 := by
                rw [hm_eq]; exact Nat.lt_floor_add_one _
              push_cast; linarith
            · have hm_eq : m = 2 * K n - 1 := min_eq_right (le_of_not_ge hcap)
              have hm1 : ((m + 1 : ℕ) : ℝ) = 2 * (K n : ℝ) := by
                have hK1 : 1 ≤ K n := Nat.succ_le_succ (Nat.zero_le _)
                have : m + 1 = 2 * K n := by omega
                exact_mod_cast this
              linarith
      -- Pointwise bound on each shell `S k` (`k ∈ [K n, 2 K n)`)
      have hshell_bound : ∀ k ∈ Finset.Ico (K n) (2 * K n),
          ∫⁻ x in Ω₀ ∩ S k, ENNReal.ofReal
            (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
          ENNReal.ofReal (C_err * (K n : ℝ) ^ (α - (N : ℝ))) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hpt : ∀ x ∈ Ω₀ ∩ S k,
            ENNReal.ofReal (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ≤
            ENNReal.ofReal (C_grad ^ (N : ℝ) * C_wt * (K n : ℝ) ^ (α - (N : ℝ)) *
              Real.exp ((N : ℝ) * ((k : ℝ) + 1))) := by
          intro x hx
          have hx0 : x ≠ 0 := hx.1.2
          have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hle_k : ‖x‖ ≤ Real.exp (-(k : ℝ)) := by
            simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx.2.1
          have hge_k1 : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ ‖x‖ := by
            simpa only [S, Metric.mem_ball, dist_zero_right, not_lt] using hx.2.2
          have hlog_lo : (K n : ℝ) ≤ -Real.log ‖x‖ := by
            have hk_ge : (K n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have h1 : Real.log ‖x‖ ≤ -(k : ℝ) := by
              rw [← Real.log_exp (-(k : ℝ))]; exact Real.log_le_log hxpos hle_k
            linarith
          have hlog_hi : -Real.log ‖x‖ ≤ 2 * (K n : ℝ) := by
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (K n : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hk.2
            have h1 : -((k + 1 : ℕ) : ℝ) ≤ Real.log ‖x‖ := by
              rw [← Real.log_exp (-((k + 1 : ℕ) : ℝ))]
              exact Real.log_le_log (Real.exp_pos _) hge_k1
            linarith
          have habs_log : |Real.log ‖x‖| = -Real.log ‖x‖ :=
            abs_of_neg (by linarith [hK_pos n])
          have hgrad_χ : ‖gradient (χ n) x‖ ≤ Mf / ((K n : ℝ) * ‖x‖) := by
            have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
              isClosed_singleton.isOpen_compl
            have hev : χ n =ᶠ[𝓝 x] fun y ↦ f ((-Real.log ‖y‖) / (K n : ℝ)) :=
              Filter.eventually_of_mem (hopen.mem_nhds hx0) fun y hy ↦ by
                simp [χ, Set.mem_compl_singleton_iff.mp hy]
            have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
                (-Real.log ‖y‖) / (K n : ℝ))
                (((K n : ℝ)⁻¹ • (-(‖x‖ ^ (-2 : ℝ)) • innerSL ℝ x))) x := by
              simpa only [div_eq_inv_mul] using (hasFDerivAt_neg_log_norm hx0).const_mul (K n : ℝ)⁻¹
            have hcomp := (hf_cd.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x hinner
            have hgrad_eq : gradient (χ n) x =
                (deriv f ((-Real.log ‖x‖) / (K n : ℝ)) * (-(K n : ℝ)⁻¹ * ‖x‖ ^ (-2 : ℝ))) • x := by
              rw [gradient, hev.fderiv_eq,
                show (fun y ↦ f ((-Real.log ‖y‖) / (K n : ℝ))) =
                  f ∘ (fun y ↦ (-Real.log ‖y‖) / (K n : ℝ)) from rfl, hcomp.fderiv]
              apply ext_inner_right ℝ; intro v
              rw [InnerProductSpace.toDual_symm_apply]
              simp only [smul_apply, neg_smul, neg_apply, innerSL_apply_apply,
                real_inner_smul_left, smul_eq_mul]
              ring
            rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_pos (inv_pos.mpr (hK_pos n)),
              abs_of_pos (Real.rpow_pos_of_pos hxpos _), mul_assoc, mul_assoc,
              ← Real.rpow_add_one hxpos.ne', show (-2 : ℝ) + 1 = -1 by norm_num,
              Real.rpow_neg_one, ← mul_inv, mul_comm (K n : ℝ) ‖x‖, div_eq_mul_inv,
              mul_comm ‖x‖ (K n : ℝ)]
            exact mul_le_mul_of_nonneg_right (hMf _) (inv_nonneg.mpr (by positivity))
          have hgrad_un : gradient (u_n n) x = χ n x • gradient u x + u x • gradient (χ n) x := by
            have h1 := ((hχ_cd n).differentiable one_ne_zero x).hasFDerivAt.mul
              (hu_cd.differentiable one_ne_zero x).hasFDerivAt
            rw [gradient, show u_n n = χ n * u from rfl, h1.fderiv]
            apply ext_inner_right ℝ; intro v
            rw [InnerProductSpace.toDual_symm_apply]
            simp only [add_apply, smul_apply, smul_eq_mul,
              inner_add_left, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
          have hχ_le1 : |χ n x| ≤ 1 := by
            simp only [χ, hx0, ↓reduceIte, abs_of_nonneg (f.nonneg (x := _))]
            exact f.le_one
          have hKx_le1 : (K n : ℝ) * ‖x‖ ≤ 1 := by
            have hk_ge : (K n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have hexp_ge : (K n : ℝ) ≤ Real.exp (k : ℝ) :=
              le_trans hk_ge (le_trans (by linarith) (Real.add_one_le_exp (k : ℝ)))
            have hmul : (K n : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 := by
              rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
              exact hexp_ge
            exact le_trans (mul_le_mul_of_nonneg_left hle_k (hK_pos n).le) hmul
          have h1_le_inv : 1 ≤ ((K n : ℝ) * ‖x‖)⁻¹ := (one_le_inv₀ (by positivity)).mpr hKx_le1
          have hgn_le : ‖gradient (u_n n) x‖ ≤ C_grad / ((K n : ℝ) * ‖x‖) := by
            rw [hgrad_un, div_eq_mul_inv]
            calc ‖χ n x • gradient u x + u x • gradient (χ n) x‖
                ≤ ‖χ n x • gradient u x‖ + ‖u x • gradient (χ n) x‖ := norm_add_le _ _
              _ = |χ n x| * ‖gradient u x‖ + |u x| * ‖gradient (χ n) x‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 1 * Mg + Mu * (Mf / ((K n : ℝ) * ‖x‖)) := add_le_add
                  (mul_le_mul hχ_le1 (hMg x) (norm_nonneg _) zero_le_one)
                  (mul_le_mul (hMu x) hgrad_χ (norm_nonneg _) hMu_nonneg)
              _ ≤ Mg * ((K n : ℝ) * ‖x‖)⁻¹ + Mu * (Mf * ((K n : ℝ) * ‖x‖)⁻¹) := by
                  rw [div_eq_mul_inv]; nlinarith
              _ = C_grad * ((K n : ℝ) * ‖x‖)⁻¹ := by simp only [C_grad]; ring
          have hwt_le : |Real.log ‖x‖| ^ α ≤ C_wt * (K n : ℝ) ^ α := by
            rw [habs_log]
            by_cases hα0 : 0 ≤ α
            · calc (-Real.log ‖x‖) ^ α ≤ (2 * (K n : ℝ)) ^ α :=
                    Real.rpow_le_rpow (by linarith [hK_pos n]) hlog_hi hα0
                _ = (2 : ℝ) ^ α * (K n : ℝ) ^ α := Real.mul_rpow two_pos.le (hK_pos n).le
                _ ≤ C_wt * (K n : ℝ) ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (Real.rpow_nonneg (hK_pos n).le _)
            · push Not at hα0
              calc (-Real.log ‖x‖) ^ α ≤ (K n : ℝ) ^ α :=
                    Real.rpow_le_rpow_of_nonpos (hK_pos n) hlog_lo hα0.le
                _ = 1 * (K n : ℝ) ^ α := (one_mul _).symm
                _ ≤ C_wt * (K n : ℝ) ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (Real.rpow_nonneg (hK_pos n).le _)
          have hinv_x : ‖x‖⁻¹ ≤ Real.exp ((k : ℝ) + 1) := by
            have : Real.exp (-((k : ℝ) + 1)) ≤ ‖x‖ := by
              simpa only [Nat.cast_add, Nat.cast_one] using hge_k1
            rw [inv_le_comm₀ hxpos (Real.exp_pos _), ← Real.exp_neg]
            exact this
          refine ENNReal.ofReal_le_ofReal ?_
          have hgrad_pow : ‖gradient (u_n n) x‖ ^ (N : ℝ) ≤
              C_grad ^ (N : ℝ) * (K n : ℝ) ^ (-(N : ℝ)) * Real.exp ((N : ℝ) * ((k : ℝ) + 1)) := by
            calc ‖gradient (u_n n) x‖ ^ (N : ℝ)
                ≤ (C_grad / ((K n : ℝ) * ‖x‖)) ^ (N : ℝ) :=
                  Real.rpow_le_rpow (norm_nonneg _) hgn_le hp0.le
              _ = C_grad ^ (N : ℝ) * ((K n : ℝ)⁻¹ * ‖x‖⁻¹) ^ (N : ℝ) := by
                  rw [div_eq_mul_inv, mul_inv,
                    Real.mul_rpow hC_grad_nonneg (by positivity)]
              _ = C_grad ^ (N : ℝ) * ((K n : ℝ) ^ (-(N : ℝ)) * (‖x‖⁻¹) ^ (N : ℝ)) := by
                  rw [Real.mul_rpow (inv_nonneg.mpr (hK_pos n).le) (inv_nonneg.mpr hxpos.le),
                    Real.inv_rpow (hK_pos n).le, ← Real.rpow_neg (hK_pos n).le]
              _ ≤ C_grad ^ (N : ℝ) * ((K n : ℝ) ^ (-(N : ℝ)) *
                    (Real.exp ((k : ℝ) + 1)) ^ (N : ℝ)) := by
                  gcongr
              _ = C_grad ^ (N : ℝ) * (K n : ℝ) ^ (-(N : ℝ)) *
                    Real.exp ((N : ℝ) * ((k : ℝ) + 1)) := by
                  rw [← Real.exp_mul, mul_comm ((k : ℝ) + 1) (N : ℝ)]; ring
          calc ‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α
              ≤ (C_grad ^ (N : ℝ) * (K n : ℝ) ^ (-(N : ℝ)) * Real.exp ((N : ℝ) * ((k : ℝ) + 1))) *
                  (C_wt * (K n : ℝ) ^ α) :=
                mul_le_mul hgrad_pow hwt_le (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
            _ = C_grad ^ (N : ℝ) * C_wt * ((K n : ℝ) ^ α * (K n : ℝ) ^ (-(N : ℝ))) *
                  Real.exp ((N : ℝ) * ((k : ℝ) + 1)) := by ring
            _ = C_grad ^ (N : ℝ) * C_wt * (K n : ℝ) ^ (α - (N : ℝ)) *
                  Real.exp ((N : ℝ) * ((k : ℝ) + 1)) := by
                rw [← Real.rpow_add (hK_pos n), sub_eq_add_neg]
        have hS_meas : MeasurableSet (Ω₀ ∩ S k) :=
          hΩ₀.measurableSet.inter (Metric.isClosed_closedBall.measurableSet.diff
            Metric.isOpen_ball.measurableSet)
        calc ∫⁻ x in Ω₀ ∩ S k, ENNReal.ofReal
              (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume
            ≤ ∫⁻ _ in Ω₀ ∩ S k, ENNReal.ofReal (C_grad ^ (N : ℝ) * C_wt *
                (K n : ℝ) ^ (α - (N : ℝ)) * Real.exp ((N : ℝ) * ((k : ℝ) + 1))) ∂volume :=
              setLIntegral_mono' hS_meas hpt
          _ = ENNReal.ofReal (C_grad ^ (N : ℝ) * C_wt * (K n : ℝ) ^ (α - (N : ℝ)) *
                Real.exp ((N : ℝ) * ((k : ℝ) + 1))) * volume (Ω₀ ∩ S k) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (C_grad ^ (N : ℝ) * C_wt * (K n : ℝ) ^ (α - (N : ℝ)) *
                Real.exp ((N : ℝ) * ((k : ℝ) + 1))) *
                volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (Real.exp (-(k : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (measure_mono (inter_subset_right.trans sdiff_subset)) zero_le
          _ = ENNReal.ofReal (C_err * (K n : ℝ) ^ (α - (N : ℝ))) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
              have hvol : (volume : Measure (EuclideanSpace ℝ (Fin N)))
                  (Metric.closedBall 0 (Real.exp (-(k : ℝ)))) =
                  ENNReal.ofReal ((Real.exp (-(k : ℝ))) ^ N) *
                    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
                rw [Measure.addHaar_closedBall_eq_addHaar_ball,
                  Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin N))
                    (Real.exp_pos _).le, finrank_euclideanSpace_fin]
              rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
              have hexp : (N : ℝ) * ((k : ℝ) + 1) + (N : ℝ) * -(k : ℝ) = (N : ℝ) := by ring
              rw [hexp]; simp only [C_err]; ring
      -- Split `Ω₀ ∩ B` into inner ball (where `u_n = 0`) and the `K n` dyadic shells
      set U : Set (EuclideanSpace ℝ (Fin N)) :=
        ⋃ k ∈ Finset.Ico (K n) (2 * K n), (Ω₀ ∩ S k)
      have hB_eq : ∫⁻ x in Ω₀ ∩ B, ENNReal.ofReal
            (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
          ∫⁻ x in U, ENNReal.ofReal
            (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := by
        have hsub_ae : ∀ x ∈ Ω₀ ∩ B, x ∉ U →
            ENNReal.ofReal (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) = 0 := by
          intro x hx hnotU
          rcases hB_in x hx with hlt | ⟨k, hk, hxk⟩
          · have hev : u_n n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
              (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
              fun y hy ↦ by simp only [u_n, hχ_zero_ball n y hy, zero_mul]
            have h0g : gradient (u_n n) x = 0 := by
              rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
            rw [h0g, norm_zero, Real.zero_rpow hp0.ne', zero_mul, ENNReal.ofReal_zero]
          · exact (hnotU (mem_biUnion hk ⟨hx.1, hxk⟩)).elim
        have hU_meas : MeasurableSet U :=
          Finset.measurableSet_biUnion _ fun k _ ↦ hΩ₀.measurableSet.inter
            (Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet)
        rw [← lintegral_indicator
            (hΩ₀.measurableSet.inter Metric.isClosed_closedBall.measurableSet),
          ← lintegral_indicator hU_meas]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Ω₀ ∩ B
        · by_cases hxU : x ∈ U
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxU]
          · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxU, hsub_ae x hx hxU]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
      calc ∫⁻ x in Ω₀ ∩ B, ENNReal.ofReal
            (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume
          ≤ ∫⁻ x in U, ENNReal.ofReal
              (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := hB_eq
        _ ≤ ∑ k ∈ Finset.Ico (K n) (2 * K n),
              ∫⁻ x in Ω₀ ∩ S k, ENNReal.ofReal
                (‖gradient (u_n n) x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume :=
            TauCeti.lintegral_biUnion_finset_le _ _ _
        _ ≤ ∑ _k ∈ Finset.Ico (K n) (2 * K n),
              ENNReal.ofReal (C_err * (K n : ℝ) ^ (α - (N : ℝ))) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
            Finset.sum_le_sum hshell_bound
        _ = err n := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 * K n - K n = K n by omega, nsmul_eq_mul,
              ← mul_assoc, ← ENNReal.ofReal_natCast (K n),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            simp only [err]
            congr 2
            calc (K n : ℝ) * (C_err * (K n : ℝ) ^ (α - (N : ℝ)))
                = C_err * ((K n : ℝ) ^ (α - (N : ℝ)) * (K n : ℝ)) := by ring
              _ = C_err * (K n : ℝ) ^ (α + 1 - (N : ℝ)) := by
                  rw [← Real.rpow_add_one (hK_pos n).ne']; congr 2; ring
  have hfatou1 : ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ (N : ℝ) /
        (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume ≤
      liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
        (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume) atTop := by
    have hmeas : ∀ n, AEMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
          (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α)))) (volume.restrict Ω₀) := fun n ↦
      ((((hun_cc1 n).continuous.abs.measurable.pow_const (N : ℝ)).div
        ((continuous_norm.measurable.pow_const (N : ℝ)).mul
          ((continuous_abs.measurable.comp continuous_norm.measurable.log).pow_const
            _))).aemeasurable).ennreal_ofReal
    refine le_trans ?_ (MeasureTheory.lintegral_liminf_le' hmeas)
    refine setLIntegral_mono_ae' hΩ₀.measurableSet (Eventually.of_forall fun x hx ↦ ?_)
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
          (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α)))) atTop
        (𝓝 (ENNReal.ofReal (|u x| ^ (N : ℝ) /
          (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
          (continuous_abs.continuousAt.tendsto.comp (hu_pt x hx)))).div_const _)
    exact le_of_eq ht.liminf_eq.symm
  have hfatou2 : ∫⁻ x in Ω₀, ENNReal.ofReal
        (V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
      liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal
        (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume) atTop := by
    have hmeas : ∀ n, AEMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α))
        (volume.restrict Ω₀) := fun n ↦
      (hint_rem n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine le_trans ?_ (MeasureTheory.lintegral_liminf_le' hmeas)
    refine setLIntegral_mono_ae' hΩ₀.measurableSet (Eventually.of_forall fun x hx ↦ ?_)
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α))
        atTop (𝓝 (ENNReal.ofReal (V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
          (continuous_abs.continuousAt.tendsto.comp (hu_pt x hx))).const_mul (V x)).mul_const _)
    exact le_of_eq ht.liminf_eq.symm
  have hRHS_tend : Tendsto (fun n ↦
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume +
        err n) atTop
      (𝓝 (∫⁻ x in Ω₀, ENNReal.ofReal
        (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr_tend
  have hfinal :
      ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
          ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ (N : ℝ) /
            (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
        ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume ≤
      ∫⁻ x in Ω₀, ENNReal.ofReal (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume := by
    calc ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u x| ^ (N : ℝ) /
              (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
          ∫⁻ x in Ω₀, ENNReal.ofReal (V x * |u x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume
        ≤ ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
            liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
              (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume) atTop +
          liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal
            (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume) atTop :=
          add_le_add (mul_le_mul_of_nonneg_left hfatou1 zero_le) hfatou2
      _ = liminf (fun n ↦ ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
            ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
              (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume) atTop +
          liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal
            (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume) atTop := by
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      _ ≤ liminf (fun n ↦ ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
              ∫⁻ x in Ω₀, ENNReal.ofReal (|u_n n x| ^ (N : ℝ) /
                (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume +
            ∫⁻ x in Ω₀, ENNReal.ofReal
              (V x * |u_n n x| ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume) atTop :=
          ENNReal.le_liminf_add _ _
      _ ≤ liminf (fun n ↦ ∫⁻ x in Ω₀, ENNReal.ofReal
            (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume + err n) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep)
      _ = ∫⁻ x in Ω₀, ENNReal.ofReal
            (‖gradient u x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ α) ∂volume :=
          hRHS_tend.liminf_eq
  simpa only [hdiff_ae] using hfinal

end Corollary5

end Papers.arxiv_2308_10303
