module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhong Ye, Xiang Huang, Hongsheng Liu,
   Bin Dong, "Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving
   Parametric Partial Differential Equations", arXiv:2302.08263,
   https://arxiv.org/abs/2302.08263v1, DOI: https://doi.org/10.1007/s42967-023-00293-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.NonlinearWidth
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.TietzeExtension

/-!
# Visualization ODE Manifold Width Separation and Sinusoidal MAD Decoders

This module formalizes two components of Zhanhong Ye, Xiang Huang, Hongsheng Liu, and Bin Dong,
*Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving Parametric Partial
Differential Equations* (`arXiv:2302.08263v1`):

1. **Exact visualization ODE solution manifold in `C([-π, π], ℝ)`**: the parametric boundary-value
   problem `u'(x) = 2 (x - η) cos ((x - η) ^ 2)` on `(-π, π)` with boundary conditions
   `u(±π) = sin ((±π - η) ^ 2)` for `η ∈ [0, 2]`, uniqueness of its solution
   `visOdeFun η x = sin ((x - η) ^ 2)`, compactness and unit supremum norm of the induced solution
   manifold `visOdeManifold ⊆ C([-π, π], ℝ)`, vanishing nonlinear unit-ball decoder $1$-width
   (`Metric.decoderWidth visOdeManifold 1 visOdeLip = 0`) and DeVore–Howard–Micchelli manifold
   $1$-width (`Metric.manifoldWidth visOdeManifold 1 = 0`), and strict separation from the linear
   Kolmogorov $1$-width (`1 / 4 ≤ Metric.kolmogorovWidth ℝ visOdeManifold 1`).
2. **Sinusoidal Meta-Auto-Decoder (`MAD`) and inserting-latent (`MAD-IL`) neural networks**:
   smooth (`C^∞`) sinusoidal coordinate-latent networks `SinusoidalNet` and skip-concatenated
   7-layer `SinusoidalILNet`, their induced Lipschitz Banach-space decoders into
   `C(Ω, EuclideanSpace ℝ (Fin d_u))`, explicit scalar parameter-flattening equivalences
   `SinusoidalNet.flattenEquiv` and `SinusoidalILNet.flattenEquiv`, the exact parameter-count
   reduction identity and strict inequality for inserting-latent networks, and concrete non-constant
   witnesses at the Helmholtz dimensions `(2, 64, 128, 62, 2)`.

## Main declarations

* `Papers.arxiv_2302_08263.visOdeDomain`, `Papers.arxiv_2302_08263.visOdeParamSet`,
  `Papers.arxiv_2302_08263.visOdeFun`, `Papers.arxiv_2302_08263.visOdeSol`,
  `Papers.arxiv_2302_08263.visOdeManifold`: spatial interval `[-π, π]`, parameter interval
  `[0, 2]`, exact ODE solution, and solution manifold in `C([-π, π], ℝ)`.
* `Papers.arxiv_2302_08263.hasDerivAt_visOdeFun`, `Papers.arxiv_2302_08263.visOdeFun_neg_pi`,
  `Papers.arxiv_2302_08263.visOdeFun_pi`, `Papers.arxiv_2302_08263.eq_visOdeFun_of_bvp`:
  derivative, boundary values, and boundary-value uniqueness on `[-π, π]`.
* `Papers.arxiv_2302_08263.norm_visOdeSol_sub_le`,
  `Papers.arxiv_2302_08263.isCompact_visOdeManifold`,
  `Papers.arxiv_2302_08263.norm_visOdeSol_eq_one`,
  `Papers.arxiv_2302_08263.sSup_norm_visOdeManifold`,
  `Papers.arxiv_2302_08263.visOdeDecoder`,
  `Papers.arxiv_2302_08263.lipschitzWith_visOdeDecoder`,
  `Papers.arxiv_2302_08263.image_visOdeDecoder_closedBall`,
  `Papers.arxiv_2302_08263.decoderWidth_visOdeManifold`,
  `Papers.arxiv_2302_08263.injOn_visOdeSol`, `Papers.arxiv_2302_08263.visOdeHomeomorph`,
  `Papers.arxiv_2302_08263.manifoldWidth_visOdeManifold`,
  `Papers.arxiv_2302_08263.one_fourth_le_kolmogorovWidth_visOdeManifold`,
  `Papers.arxiv_2302_08263.kolmogorovWidth_visOdeManifold_pos`: nonlinear vs linear $1$-width
  separation on `C([-π, π], ℝ)`.
* `Papers.arxiv_2302_08263.concatEuclidean`, `Papers.arxiv_2302_08263.matrixFrobNNNorm`,
  `Papers.arxiv_2302_08263.sinAffineLayer`, `Papers.arxiv_2302_08263.linAffineLayer`:
  Euclidean vector concatenation, Frobenius norm, and sinusoidal / linear affine layers with
  smoothness and Lipschitz bounds.
* `Papers.arxiv_2302_08263.SinusoidalNet`, `Papers.arxiv_2302_08263.SinusoidalILNet`,
  `Papers.arxiv_2302_08263.helmholtzSinusoidalNet`,
  `Papers.arxiv_2302_08263.helmholtzSinusoidalILNet`,
  `Papers.arxiv_2302_08263.sinusoidalILNet_paramCount_lt`,
  `Papers.arxiv_2302_08263.sinusoidalNet_paramCount_helmholtz`,
  `Papers.arxiv_2302_08263.sinusoidalILNet_paramCount_helmholtz`: standard and inserting-latent
  sinusoidal decoder architectures, smoothness and Banach-space Lipschitz bounds,
  parameter-flattening equivalences, parameter-count reduction, and Helmholtz instantiations.

## Source correspondence

* `sn-article.tex` (`arXiv:2302.08263v1`):
  - `sec:MAD_L`, `as:lowdim`, `fig:MADtr`, `fig:MADinfL`:
    `Papers.arxiv_2302_08263.visOdeDomain`, `Papers.arxiv_2302_08263.visOdeParamSet`,
    `Papers.arxiv_2302_08263.visOdeFun`, `Papers.arxiv_2302_08263.visOdeSol`,
    `Papers.arxiv_2302_08263.hasDerivAt_visOdeFun`,
    `Papers.arxiv_2302_08263.visOdeFun_neg_pi`, `Papers.arxiv_2302_08263.visOdeFun_pi`,
    `Papers.arxiv_2302_08263.eq_visOdeFun_of_bvp`, `Papers.arxiv_2302_08263.visOdeManifold`,
    `Papers.arxiv_2302_08263.norm_visOdeSol_sub_le`,
    `Papers.arxiv_2302_08263.continuousOn_visOdeSol`,
    `Papers.arxiv_2302_08263.isCompact_visOdeManifold`,
    `Papers.arxiv_2302_08263.norm_visOdeSol_eq_one`,
    `Papers.arxiv_2302_08263.sSup_norm_visOdeManifold`,
    `Papers.arxiv_2302_08263.visOdeLip`, `Papers.arxiv_2302_08263.visOdeDecoder`,
    `Papers.arxiv_2302_08263.lipschitzWith_visOdeDecoder`,
    `Papers.arxiv_2302_08263.image_visOdeDecoder_closedBall`,
    `Papers.arxiv_2302_08263.decoderWidth_visOdeManifold`,
    `Papers.arxiv_2302_08263.injOn_visOdeSol`, `Papers.arxiv_2302_08263.visOdeHomeomorph`,
    `Papers.arxiv_2302_08263.manifoldWidth_visOdeManifold`,
    `Papers.arxiv_2302_08263.one_fourth_le_kolmogorovWidth_visOdeManifold`,
    `Papers.arxiv_2302_08263.kolmogorovWidth_visOdeManifold_pos`
  - `sec:MAD_L`, `sec:numerical_experiments`, `sec:helmholtz`, `fig:helmholtz_NNarch2`:
    `Papers.arxiv_2302_08263.concatEuclidean`,
    `Papers.arxiv_2302_08263.norm_concatEuclidean_sq`,
    `Papers.arxiv_2302_08263.contDiff_concatEuclidean`,
    `Papers.arxiv_2302_08263.lipschitzWith_one_concatEuclidean_right`,
    `Papers.arxiv_2302_08263.matrixFrobNNNorm`, `Papers.arxiv_2302_08263.sinAffineLayer`,
    `Papers.arxiv_2302_08263.linAffineLayer`,
    `Papers.arxiv_2302_08263.contDiff_sinAffineLayer`,
    `Papers.arxiv_2302_08263.contDiff_linAffineLayer`,
    `Papers.arxiv_2302_08263.lipschitzWith_sinAffineLayer`,
    `Papers.arxiv_2302_08263.lipschitzWith_linAffineLayer`,
    `Papers.arxiv_2302_08263.SinusoidalNet`, `Papers.arxiv_2302_08263.SinusoidalNet.eval`,
    `Papers.arxiv_2302_08263.SinusoidalNet.decoder`,
    `Papers.arxiv_2302_08263.SinusoidalNet.contDiff_eval`,
    `Papers.arxiv_2302_08263.SinusoidalNet.lipConst`,
    `Papers.arxiv_2302_08263.SinusoidalNet.lipschitzWith_decoder`,
    `Papers.arxiv_2302_08263.SinusoidalNet.paramCount`,
    `Papers.arxiv_2302_08263.SinusoidalNet.flattenEquiv`,
    `Papers.arxiv_2302_08263.SinusoidalILNet`, `Papers.arxiv_2302_08263.SinusoidalILNet.eval`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.decoder`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.contDiff_eval`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.lipConst`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.lipschitzWith_decoder`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.paramCount`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.flattenEquiv`,
    `Papers.arxiv_2302_08263.sinusoidalILNet_paramCount_add`,
    `Papers.arxiv_2302_08263.sinusoidalNet_paramCount_sub_sinusoidalILNet`,
    `Papers.arxiv_2302_08263.sinusoidalILNet_paramCount_lt`,
    `Papers.arxiv_2302_08263.sinusoidalNet_paramCount_helmholtz`,
    `Papers.arxiv_2302_08263.sinusoidalILNet_paramCount_helmholtz`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalNet`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalILNet`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalNet_eval`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalILNet_eval`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalNet_nonconstant`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalILNet_nonconstant`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_08263

open scoped NNReal Matrix

/-! ### Part A: Visualization ODE Solution Manifold and Width Separation in `C([-π, π], ℝ)` -/

/-- Closed spatial domain `[-π, π]` of the visualization ODE solution space `C([-π, π], ℝ)`. -/
@[expose] noncomputable def visOdeDomain : Set ℝ := Set.Icc (-Real.pi) Real.pi

theorem visOdeDomain_def : visOdeDomain = Set.Icc (-Real.pi) Real.pi := rfl

@[simp, grind =]
theorem mem_visOdeDomain {x : ℝ} : x ∈ visOdeDomain ↔ -Real.pi ≤ x ∧ x ≤ Real.pi := Set.mem_Icc

/-- Compactness of the closed spatial interval `visOdeDomain = [-π, π]`. -/
scoped instance instCompactSpaceVisOdeDomain : CompactSpace visOdeDomain :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Nonemptiness of the spatial interval `visOdeDomain = [-π, π]`. -/
scoped instance instNonemptyVisOdeDomain : Nonempty visOdeDomain := ⟨⟨0, by simp [Real.pi_nonneg]⟩⟩

/-- Parameter interval `[0, 2]` for the visualization ODE. -/
@[expose] def visOdeParamSet : Set ℝ := Set.Icc 0 2

theorem visOdeParamSet_def : visOdeParamSet = Set.Icc 0 2 := rfl

@[simp, grind =]
theorem mem_visOdeParamSet {η : ℝ} : η ∈ visOdeParamSet ↔ 0 ≤ η ∧ η ≤ 2 := Set.mem_Icc

/-- Compactness of the parameter interval `visOdeParamSet = [0, 2]`. -/
scoped instance instCompactSpaceVisOdeParamSet : CompactSpace visOdeParamSet :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Nonemptiness of the parameter interval `visOdeParamSet = [0, 2]`. -/
scoped instance instNonemptyVisOdeParamSet : Nonempty visOdeParamSet := ⟨⟨0, by simp⟩⟩

/-- Exact closed-form solution `u^η(x) = sin ((x - η) ^ 2)` of the visualization ODE. -/
noncomputable def visOdeFun (η x : ℝ) : ℝ := Real.sin ((x - η) ^ 2)

theorem visOdeFun_def (η x : ℝ) : visOdeFun η x = Real.sin ((x - η) ^ 2) := by rfl

/-- Exact solution `u^η` viewed as an element of the Banach space `C(visOdeDomain, ℝ)`. -/
@[expose] noncomputable def visOdeSol (η : ℝ) : C(visOdeDomain, ℝ) :=
  ⟨fun x ↦ visOdeFun η x.1, by simp only [visOdeFun_def]; fun_prop⟩

theorem visOdeSol_def (η : ℝ) :
    visOdeSol η = ⟨fun x ↦ visOdeFun η x.1, (visOdeSol η).continuous⟩ := by rfl

@[simp, grind =]
theorem visOdeSol_apply (η : ℝ) (x : visOdeDomain) : visOdeSol η x = visOdeFun η x.1 := by rfl

/-- Pointwise spatial derivative `(d/dx) visOdeFun η x = 2 * (x - η) * cos ((x - η) ^ 2)`. -/
theorem hasDerivAt_visOdeFun (η x : ℝ) :
    HasDerivAt (visOdeFun η) (2 * (x - η) * Real.cos ((x - η) ^ 2)) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (t - η) ^ 2) (2 * (x - η)) x :=
    (((hasDerivAt_id x).sub_const η).pow 2).congr_deriv (by dsimp; ring)
  exact ((Real.hasDerivAt_sin ((x - η) ^ 2)).comp x hinner).congr_deriv (by ring)

/-- Left boundary evaluation `visOdeFun η (-π) = sin ((-π - η) ^ 2)`. -/
theorem visOdeFun_neg_pi (η : ℝ) :
    visOdeFun η (-Real.pi) = Real.sin ((-Real.pi - η) ^ 2) := by rfl

/-- Right boundary evaluation `visOdeFun η π = sin ((π - η) ^ 2)`. -/
theorem visOdeFun_pi (η : ℝ) :
    visOdeFun η Real.pi = Real.sin ((Real.pi - η) ^ 2) := by rfl

/-- Uniqueness of the visualization ODE boundary-value problem on `[-π, π]`: any function
continuous on `[-π, π]` satisfying `u'(x) = 2 * (x - η) * cos ((x - η) ^ 2)` on `(-π, π)` and
`u(-π) = sin ((-π - η) ^ 2)` coincides with `visOdeFun η` throughout `[-π, π]` and satisfies the
right boundary condition `u(π) = sin ((π - η) ^ 2)`. -/
theorem eq_visOdeFun_of_bvp {u : ℝ → ℝ} {η : ℝ}
    (hcont : ContinuousOn u (Set.Icc (-Real.pi) Real.pi))
    (hderiv : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi,
      HasDerivAt u (2 * (x - η) * Real.cos ((x - η) ^ 2)) x)
    (hbc : u (-Real.pi) = Real.sin ((-Real.pi - η) ^ 2)) :
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x = visOdeFun η x) ∧
      u Real.pi = Real.sin ((Real.pi - η) ^ 2) := by
  have hall : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x = visOdeFun η x := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hlt
    · exact hbc.trans (visOdeFun_neg_pi η).symm
    · let g : ℝ → ℝ := u - visOdeFun η
      have hv_cont : ContinuousOn (visOdeFun η) (Set.Icc (-Real.pi) Real.pi) := by
        rw [funext (visOdeFun_def η)]; fun_prop
      have hg_cont : ContinuousOn g (Set.Icc (-Real.pi) x) :=
        (hcont.sub hv_cont).mono (Set.Icc_subset_Icc_right hx.2)
      have hg_deriv : ∀ t ∈ Set.Ioo (-Real.pi) x, HasDerivAt g 0 t := fun t ht ↦
        ((hderiv t ⟨ht.1, ht.2.trans_le hx.2⟩).sub (hasDerivAt_visOdeFun η t)).congr_deriv
          (sub_self _)
      obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv
      have hsub : g x - g (-Real.pi) = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      have hg0 : g (-Real.pi) = 0 := by simp [g, hbc, visOdeFun_neg_pi]
      linarith [show g x = u x - visOdeFun η x from rfl]
  exact ⟨hall, (hall Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩).trans (visOdeFun_pi η)⟩

/-- Solution manifold `{visOdeSol η | η ∈ [0, 2]}` in the Banach space `C(visOdeDomain, ℝ)`. -/
noncomputable def visOdeManifold : Set C(visOdeDomain, ℝ) := visOdeSol '' visOdeParamSet

theorem visOdeManifold_def : visOdeManifold = visOdeSol '' visOdeParamSet := by rfl

private lemma hasDerivAt_visOdeFun_param (x η : ℝ) :
    HasDerivAt (fun t ↦ visOdeFun t x) (-2 * (x - η) * Real.cos ((x - η) ^ 2)) η := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (-2 * (x - η)) η :=
    (((hasDerivAt_id η).const_sub x).pow 2).congr_deriv (by dsimp; ring)
  exact ((Real.hasDerivAt_sin ((x - η) ^ 2)).comp η hinner).congr_deriv (by ring)

/-- Explicit Lipschitz continuity of the solution operator `η ↦ visOdeSol η` on `[0, 2]` with
respect to the supremum norm on `C([-π, π], ℝ)`. -/
theorem norm_visOdeSol_sub_le {η₁ η₂ : ℝ} (hη₁ : η₁ ∈ visOdeParamSet)
    (hη₂ : η₂ ∈ visOdeParamSet) :
    ‖visOdeSol η₁ - visOdeSol η₂‖ ≤ 2 * (Real.pi + 2) * |η₁ - η₂| := by
  rw [(visOdeSol η₁ - visOdeSol η₂).norm_le (by positivity)]
  intro x
  simp only [ContinuousMap.sub_apply, visOdeSol_apply, Real.norm_eq_abs]
  by_cases heq : η₁ = η₂
  · simp [heq]
  · set a : ℝ := min η₁ η₂
    set b : ℝ := max η₁ η₂
    have hab : a < b := min_lt_max.mpr heq
    have ha_mem : 0 ≤ a := le_min hη₁.1 hη₂.1
    have hb_mem : b ≤ 2 := max_le hη₁.2 hη₂.2
    let φ : ℝ → ℝ := fun t ↦ visOdeFun t x.1
    have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
      have hfn : φ = fun t ↦ Real.sin ((x.1 - t) ^ 2) := funext fun t ↦ visOdeFun_def t x.1
      rw [hfn]; fun_prop
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hab hφ_cont
      (fun t _ ↦ hasDerivAt_visOdeFun_param x.1 t)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hdiff_eq : |visOdeFun η₁ x.1 - visOdeFun η₂ x.1| = |φ b - φ a| := by
      rcases le_total η₁ η₂ with hle | hle
      · simp [a, b, φ, min_eq_left hle, max_eq_right hle, abs_sub_comm]
      · simp [a, b, φ, min_eq_right hle, max_eq_left hle]
    have hab_abs : b - a = |η₁ - η₂| := by
      rcases le_total η₁ η₂ with hle | hle
      · simp [a, b, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      · simp [a, b, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hxc : |x.1 - c| ≤ Real.pi + 2 := by
      have hx_mem := mem_visOdeDomain.mp x.2
      rw [abs_le]
      exact ⟨by linarith [hx_mem.1, hc.2.le.trans hb_mem],
        by linarith [hx_mem.2, ha_mem.trans hc.1.le]⟩
    have hderiv_le : |-2 * (x.1 - c) * Real.cos ((x.1 - c) ^ 2)| ≤ 2 * (Real.pi + 2) := by
      rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      calc
        2 * |x.1 - c| * |Real.cos ((x.1 - c) ^ 2)| ≤ 2 * (Real.pi + 2) * 1 := by
          gcongr; exact Real.abs_cos_le_one _
        _ = 2 * (Real.pi + 2) := mul_one _
    have hprod : φ b - φ a = (-2 * (x.1 - c) * Real.cos ((x.1 - c) ^ 2)) * (b - a) :=
      ((eq_div_iff hba_pos.ne').mp hslope).symm
    rw [hdiff_eq, hprod, abs_mul, abs_of_pos hba_pos, hab_abs]
    exact mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)

/-- Continuity of `visOdeSol` on the parameter interval `visOdeParamSet`. -/
theorem continuousOn_visOdeSol : ContinuousOn visOdeSol visOdeParamSet := by
  rw [Metric.continuousOn_iff]
  intro η₁ hη₁ ε hε
  have hpos : 0 < 2 * (Real.pi + 2) := by positivity
  refine ⟨ε / (2 * (Real.pi + 2)), div_pos hε hpos, fun η₂ hη₂ hdist ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  calc
    ‖visOdeSol η₁ - visOdeSol η₂‖ ≤ 2 * (Real.pi + 2) * |η₁ - η₂| := norm_visOdeSol_sub_le hη₁ hη₂
    _ = 2 * (Real.pi + 2) * dist η₂ η₁ := by rw [Real.dist_eq, abs_sub_comm]
    _ < 2 * (Real.pi + 2) * (ε / (2 * (Real.pi + 2))) := mul_lt_mul_of_pos_left hdist hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- The exact solution manifold `visOdeManifold` is compact in `C([-π, π], ℝ)`. -/
theorem isCompact_visOdeManifold : IsCompact visOdeManifold :=
  isCompact_Icc.image_of_continuousOn continuousOn_visOdeSol

/-- Every solution `visOdeSol η` for `η ∈ [0, 2]` has exact supremum norm `1` on `[-π, π]`. -/
theorem norm_visOdeSol_eq_one {η : ℝ} (hη : η ∈ visOdeParamSet) : ‖visOdeSol η‖ = 1 := by
  have hη' := mem_visOdeParamSet.mp hη
  refine le_antisymm ((visOdeSol η).norm_le zero_le_one |>.mpr fun x ↦ ?_) ?_
  · simpa [visOdeFun_def, Real.norm_eq_abs] using Real.abs_sin_le_one ((x.1 - η) ^ 2)
  · set s : ℝ := Real.sqrt (Real.pi / 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
    have hs_le_two : s ≤ 2 := by nlinarith [Real.pi_lt_four]
    rcases le_or_gt η 1 with hle | hgt
    · let x₀ : visOdeDomain := ⟨η + s, mem_visOdeDomain.mpr
        ⟨by linarith [Real.pi_gt_three, hη'.1], by linarith [Real.pi_gt_three]⟩⟩
      have hval : ‖visOdeSol η x₀‖ = 1 := by simp [x₀, visOdeFun_def, hs_sq, Real.sin_pi_div_two]
      exact hval.symm.le.trans ((visOdeSol η).norm_coe_le_norm x₀)
    · let x₀ : visOdeDomain := ⟨η - s, mem_visOdeDomain.mpr
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three, hη'.2]⟩⟩
      have hval : ‖visOdeSol η x₀‖ = 1 := by simp [x₀, visOdeFun_def, hs_sq, Real.sin_pi_div_two]
      exact hval.symm.le.trans ((visOdeSol η).norm_coe_le_norm x₀)

/-- Supremum of norms across `visOdeManifold` equals `1`. -/
theorem sSup_norm_visOdeManifold : sSup (norm '' visOdeManifold) = 1 := by
  have himg : norm '' visOdeManifold = {1} := by
    ext r
    simp only [visOdeManifold_def, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩; exact norm_visOdeSol_eq_one hη,
      by rintro rfl; exact ⟨visOdeSol 0, ⟨0, by simp, rfl⟩, norm_visOdeSol_eq_one (by simp)⟩⟩
  rw [himg, csSup_singleton]

/-- Explicit Lipschitz constant `2 * (π + 2)` of the unit-ball visualization ODE decoder. -/
noncomputable def visOdeLip : ℝ≥0 := ⟨2 * (Real.pi + 2), by positivity⟩

theorem visOdeLip_def : visOdeLip = ⟨2 * (Real.pi + 2), by positivity⟩ := by rfl

@[simp, grind =]
theorem coe_visOdeLip : (visOdeLip : ℝ) = 2 * (Real.pi + 2) := by rfl

/-- Explicit unit-ball decoder `EuclideanSpace ℝ (Fin 1) → C(visOdeDomain, ℝ)` clamping the latent
coordinate `z 0` to `[-1, 1]` and shifting into `[0, 2]`. -/
noncomputable def visOdeDecoder (z : EuclideanSpace ℝ (Fin 1)) : C(visOdeDomain, ℝ) :=
  visOdeSol (max (-1) (min 1 (z 0)) + 1)

theorem visOdeDecoder_def (z : EuclideanSpace ℝ (Fin 1)) :
    visOdeDecoder z = visOdeSol (max (-1) (min 1 (z 0)) + 1) := by rfl

private lemma clampShift_mem_visOdeParamSet (r : ℝ) :
    max (-1) (min 1 r) + 1 ∈ visOdeParamSet := by
  rw [mem_visOdeParamSet]
  exact ⟨by linarith [le_max_left (-1) (min 1 r)],
    by linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 r)]⟩

/-- The unit-ball decoder `visOdeDecoder` is `visOdeLip`-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lipschitzWith_visOdeDecoder : LipschitzWith visOdeLip visOdeDecoder := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  set t₁ : ℝ := max (-1) (min 1 (z₁ 0)) + 1
  set t₂ : ℝ := max (-1) (min 1 (z₂ 0)) + 1
  have hclamp : LipschitzWith 1 (fun r : ℝ ↦ max (-1) (min 1 r)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have ht_le : |t₁ - t₂| ≤ |z₁ 0 - z₂ 0| := by
    have hsub : t₁ - t₂ = max (-1) (min 1 (z₁ 0)) - max (-1) (min 1 (z₂ 0)) := by
      dsimp [t₁, t₂]; ring
    rw [hsub]; simpa [Real.dist_eq] using hclamp.dist_le_mul (z₁ 0) (z₂ 0)
  have hz_le : |z₁ 0 - z₂ 0| ≤ dist z₁ z₂ := by
    have hsq : ‖z₁ 0 - z₂ 0‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (z₁ - z₂)) (by simpa [sq] using hsq)
  rw [dist_eq_norm, coe_visOdeLip]
  exact (norm_visOdeSol_sub_le (clampShift_mem_visOdeParamSet _)
      (clampShift_mem_visOdeParamSet _)).trans
    (mul_le_mul_of_nonneg_left (ht_le.trans hz_le) (by positivity))

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 1)` maps onto `visOdeManifold` under
`visOdeDecoder`. -/
theorem image_visOdeDecoder_closedBall :
    visOdeDecoder '' Metric.closedBall 0 1 = visOdeManifold := by
  ext u
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, visOdeManifold_def]
  constructor
  · rintro ⟨z, -, rfl⟩
    exact ⟨max (-1) (min 1 (z 0)) + 1, clampShift_mem_visOdeParamSet (z 0), rfl⟩
  · rintro ⟨η, hη, rfl⟩
    have hη' := mem_visOdeParamSet.mp hη
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![η - 1]
    have hz : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp only [z, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        nlinarith [hη'.1, hη'.2]
      exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)
    have hclamp : max (-1) (min 1 (η - 1)) + 1 = η := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    exact ⟨z, hz, by simp [visOdeDecoder_def, z, hclamp]⟩

/-- The visualization ODE solution manifold has vanishing $(1, 2(\pi + 2))$-decoder width on
`C([-π, π], ℝ)`. -/
theorem decoderWidth_visOdeManifold : Metric.decoderWidth visOdeManifold 1 visOdeLip = 0 :=
  Metric.decoderWidth_eq_zero_of_subset lipschitzWith_visOdeDecoder
    image_visOdeDecoder_closedBall.symm.subset

/-- Injectivity of the parameter-to-solution operator `visOdeSol` on `[0, 2]`. -/
theorem injOn_visOdeSol : Set.InjOn visOdeSol visOdeParamSet := by
  intro η₁ hη₁ η₂ _ hsol
  have hη₁' := mem_visOdeParamSet.mp hη₁
  have hη₁_ioo : η₁ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hη₁'.1], by linarith [Real.pi_gt_three, hη₁'.2]⟩
  have heval_eq : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, visOdeFun η₁ x = visOdeFun η₂ x := fun x hx ↦
    congr_arg (fun f : C(visOdeDomain, ℝ) ↦ f ⟨x, Set.Ioo_subset_Icc_self hx⟩) hsol
  have hsin : Real.sin ((η₁ - η₂) ^ 2) = 0 := by
    simpa [visOdeFun_def] using (heval_eq η₁ hη₁_ioo).symm
  have hev : visOdeFun η₁ =ᶠ[nhds η₁] visOdeFun η₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (-Real.pi) Real.pi, isOpen_Ioo.mem_nhds hη₁_ioo, heval_eq⟩
  have hd₁ : HasDerivAt (visOdeFun η₂) 0 η₁ :=
    ((hasDerivAt_visOdeFun η₁ η₁).congr_deriv (by ring)).congr_of_eventuallyEq hev.symm
  have hderiv_zero : 2 * (η₁ - η₂) * Real.cos ((η₁ - η₂) ^ 2) = 0 :=
    (hasDerivAt_visOdeFun η₂ η₁).unique hd₁
  have hcos_ne : Real.cos ((η₁ - η₂) ^ 2) ≠ 0 := fun hcos ↦ by
    have hsq := Real.sin_sq_add_cos_sq ((η₁ - η₂) ^ 2)
    simp [hsin, hcos] at hsq
  linarith [(mul_eq_zero.mp hderiv_zero).resolve_right hcos_ne]

/-- Canonical homeomorphism between the parameter interval `visOdeParamSet = [0, 2]` and the
solution manifold `visOdeManifold ⊆ C([-π, π], ℝ)`. -/
noncomputable def visOdeHomeomorph : visOdeParamSet ≃ₜ visOdeManifold :=
  let e : visOdeParamSet ≃ visOdeManifold :=
    Equiv.ofBijective (fun η ↦ ⟨visOdeSol η.1, ⟨η.1, η.2, rfl⟩⟩)
      ⟨fun a b hab ↦ Subtype.ext (injOn_visOdeSol a.2 b.2 (Subtype.ext_iff.mp hab)),
        by rintro ⟨_, ⟨η, hη, rfl⟩⟩; exact ⟨⟨η, hη⟩, rfl⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := e) <| by
    change Continuous (fun η : visOdeParamSet ↦
      (⟨visOdeSol η.1, ⟨η.1, η.2, rfl⟩⟩ : visOdeManifold))
    exact Continuous.subtype_mk
      (continuousOn_visOdeSol.comp_continuous continuous_subtype_val fun η ↦ η.2) _

@[simp, grind =]
theorem visOdeHomeomorph_apply_coe (η : visOdeParamSet) :
    (visOdeHomeomorph η : C(visOdeDomain, ℝ)) = visOdeSol η.1 := by rfl

@[simp]
theorem visOdeSol_visOdeHomeomorph_symm (u : visOdeManifold) :
    visOdeSol (visOdeHomeomorph.symm u).1 = u.1 :=
  (visOdeHomeomorph_apply_coe (visOdeHomeomorph.symm u)).symm.trans
    (congr_arg Subtype.val (visOdeHomeomorph.apply_symm_apply u))

/-- The visualization ODE solution manifold has vanishing continuous DeVore–Howard–Micchelli
manifold $1$-width on `C([-π, π], ℝ)`. -/
theorem manifoldWidth_visOdeManifold : Metric.manifoldWidth visOdeManifold 1 = 0 := by
  let invMap : C(visOdeManifold, ℝ) :=
    ⟨fun u ↦ (visOdeHomeomorph.symm u).1,
      continuous_subtype_val.comp visOdeHomeomorph.symm.continuous⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isCompact_visOdeManifold.isClosed invMap
  let enc : C(visOdeDomain, ℝ) → EuclideanSpace ℝ (Fin 1) := fun u ↦ WithLp.toLp 2 ![g u - 1]
  have henc : Continuous enc :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i; exact g.continuous.sub continuous_const)
  refine Metric.manifoldWidth_eq_zero_of_eqOn henc lipschitzWith_visOdeDecoder.continuous ?_
  intro u hu
  have hgu : g u = (visOdeHomeomorph.symm ⟨u, hu⟩).1 :=
    congr_arg (fun φ : C(visOdeManifold, ℝ) ↦ φ ⟨u, hu⟩) hg
  have hη_mem := mem_visOdeParamSet.mp (visOdeHomeomorph.symm ⟨u, hu⟩).2
  have hclamp : max (-1) (min 1 (g u - 1)) + 1 = (visOdeHomeomorph.symm ⟨u, hu⟩).1 := by
    rw [hgu, min_eq_right (by linarith [hη_mem.2]), max_eq_right (by linarith [hη_mem.1])]; ring
  simp [visOdeDecoder_def, enc, hclamp]

/-- **Linear vs nonlinear width separation**: every $1$-dimensional linear subspace of
`C([-π, π], ℝ)` incurs worst-case supremum-norm approximation error at least `1 / 4` on
`visOdeManifold`, so `1 / 4 ≤ Metric.kolmogorovWidth ℝ visOdeManifold 1`. -/
theorem one_fourth_le_kolmogorovWidth_visOdeManifold :
    (1 / 4 : ℝ) ≤ Metric.kolmogorovWidth ℝ visOdeManifold 1 := by
  have hbdd : Bornology.IsBounded visOdeManifold := isCompact_visOdeManifold.isBounded
  refine (Metric.le_kolmogorovWidth_iff hbdd).mpr fun V hV ↦ ?_
  set x₁ : ℝ := Real.sqrt (Real.pi / 6)
  have hx₁_nonneg : 0 ≤ x₁ := Real.sqrt_nonneg _
  have hx₁_sq : x₁ ^ 2 = Real.pi / 6 := Real.sq_sqrt (by positivity)
  have hx₁_le_one : x₁ ≤ 1 := by nlinarith [Real.pi_lt_four]
  let p₀ : visOdeDomain := ⟨0, mem_visOdeDomain.mpr ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  let p₁ : visOdeDomain := ⟨x₁, mem_visOdeDomain.mpr
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩⟩
  let ev : C(visOdeDomain, ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun f ↦ WithLp.toLp 2 ![f p₀, f p₁]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := V.map ev
  have hW_rank : Module.rank ℝ W ≤ 1 := by
    have h := (lift_rank_map_le ev V).trans (Cardinal.lift_le.mpr hV)
    simpa using h
  have hW_fin : Module.finrank ℝ W ≤ 1 := by
    rw [← Module.finrank_eq_rank] at hW_rank; exact_mod_cast hW_rank
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wᗮ)
  obtain ⟨w, hw0⟩ := exists_ne (0 : Wᗮ)
  let wE : EuclideanSpace ℝ (Fin 2) := w
  have hwE_ne : wE ≠ 0 := Submodule.coe_eq_zero.not.mpr hw0
  set s : ℝ := |wE 0| + |wE 1|
  have hs_pos : 0 < s := by
    by_contra! hs_le
    have h0 : wE 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (wE 0), abs_nonneg (wE 1)])
    have h1 : wE 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (wE 0), abs_nonneg (wE 1)])
    exact hwE_ne (by ext i; fin_cases i <;> assumption)
  set a : ℝ := wE 0 / s
  set b : ℝ := wE 1 / s
  have hab_one : |a| + |b| = 1 := by
    simp only [a, b, abs_div, abs_of_pos hs_pos]; rw [← add_div, div_self hs_pos.ne']
  have horth : ∀ v ∈ V, a * v p₀ + b * v p₁ = 0 := by
    intro v hv
    have hin : inner ℝ wE (ev v) = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal W wE).mp w.2 (ev v) ⟨v, hv, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hin
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial] at hin
    have hmul : wE 0 * v p₀ + wE 1 * v p₁ = 0 := by linarith
    calc
      a * v p₀ + b * v p₁ = (wE 0 * v p₀ + wE 1 * v p₁) / s := by simp only [a, b]; ring
      _ = 0 := by rw [hmul, zero_div]
  have hfunc_le : ∀ f : C(visOdeDomain, ℝ),
      |a * f p₀ + b * f p₁| ≤ Metric.infDist f (V : Set C(visOdeDomain, ℝ)) := fun f ↦
    (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv ↦ by
      have heq : a * f p₀ + b * f p₁ = a * (f p₀ - v p₀) + b * (f p₁ - v p₁) := by
        linarith [horth v hv]
      have hp₀ : |f p₀ - v p₀| ≤ ‖f - v‖ := (f - v).norm_coe_le_norm p₀
      have hp₁ : |f p₁ - v p₁| ≤ ‖f - v‖ := (f - v).norm_coe_le_norm p₁
      calc
        |a * f p₀ + b * f p₁| = |a * (f p₀ - v p₀) + b * (f p₁ - v p₁)| := by rw [heq]
        _ ≤ |a| * |f p₀ - v p₀| + |b| * |f p₁ - v p₁| := by
          simpa [abs_mul] using abs_add_le (a * (f p₀ - v p₀)) (b * (f p₁ - v p₁))
        _ ≤ |a| * ‖f - v‖ + |b| * ‖f - v‖ := by gcongr
        _ = dist f v := by rw [← add_mul, hab_one, one_mul, dist_eq_norm]
  let u₀ : C(visOdeDomain, ℝ) := visOdeSol 0
  let u₁ : C(visOdeDomain, ℝ) := visOdeSol x₁
  have hu₀_mem : u₀ ∈ visOdeManifold := ⟨0, by simp, rfl⟩
  have hu₁_mem : u₁ ∈ visOdeManifold := ⟨x₁, mem_visOdeParamSet.mpr ⟨hx₁_nonneg, by linarith⟩, rfl⟩
  have hu₀_p₀ : u₀ p₀ = 0 := by simp [u₀, p₀, visOdeFun_def]
  have hu₀_p₁ : u₀ p₁ = 1 / 2 := by simp [u₀, p₁, visOdeFun_def, hx₁_sq, Real.sin_pi_div_six]
  have hu₁_p₀ : u₁ p₀ = 1 / 2 := by simp [u₁, p₀, visOdeFun_def, hx₁_sq, Real.sin_pi_div_six]
  have hu₁_p₁ : u₁ p₁ = 0 := by simp [u₁, p₁, visOdeFun_def]
  have hbddV := Metric.bddAbove_image_infDist_of_isBounded hbdd V
  have hb_le : |b| / 2 ≤ Metric.worstApproxError visOdeManifold V := by
    have hval : |a * u₀ p₀ + b * u₀ p₁| = |b| / 2 := by
      rw [hu₀_p₀, hu₀_p₁, mul_zero, zero_add, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; ring
    exact hval ▸ (hfunc_le u₀).trans (Metric.infDist_le_worstApproxError hbddV hu₀_mem)
  have ha_le : |a| / 2 ≤ Metric.worstApproxError visOdeManifold V := by
    have hval : |a * u₁ p₀ + b * u₁ p₁| = |a| / 2 := by
      rw [hu₁_p₀, hu₁_p₁, mul_zero, add_zero, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; ring
    exact hval ▸ (hfunc_le u₁).trans (Metric.infDist_le_worstApproxError hbddV hu₁_mem)
  linarith

/-- Strict positivity of the linear Kolmogorov $1$-width of `visOdeManifold` in `C([-π, π], ℝ)`. -/
theorem kolmogorovWidth_visOdeManifold_pos : 0 < Metric.kolmogorovWidth ℝ visOdeManifold 1 :=
  lt_of_lt_of_le (by norm_num) one_fourth_le_kolmogorovWidth_visOdeManifold

/-! ### Part B: Sinusoidal MAD and Inserting-Latent (`MAD-IL`) Neural Network Decoders -/

/-- Concatenation of `x : EuclideanSpace ℝ (Fin m)` and `y : EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def concatEuclidean {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

theorem concatEuclidean_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    concatEuclidean x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := by rfl

@[simp, grind =]
theorem concatEuclidean_castAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    concatEuclidean x y (Fin.castAdd n i) = x i := by simp [concatEuclidean_def]

@[simp, grind =]
theorem concatEuclidean_natAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    concatEuclidean x y (Fin.natAdd m j) = y j := by simp [concatEuclidean_def]

/-- Squared Euclidean norm identity `‖concatEuclidean x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_concatEuclidean_sq {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖concatEuclidean x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]; simp

private lemma concatEuclidean_sub {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    concatEuclidean x₁ y₁ - concatEuclidean x₂ y₂ = concatEuclidean (x₁ - x₂) (y₁ - y₂) := by
  ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

/-- Joint `C^∞` smoothness of Euclidean vector concatenation `concatEuclidean`. -/
theorem contDiff_concatEuclidean {m n : ℕ} :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        concatEuclidean p.1 p.2) := by
  rw [contDiff_piLp]
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [concatEuclidean_castAdd]
    exact (contDiff_piLp_apply (p := 2) (E := fun _ : Fin m ↦ ℝ) (i := i)).comp contDiff_fst
  · simp only [concatEuclidean_natAdd]
    exact (contDiff_piLp_apply (p := 2) (E := fun _ : Fin n ↦ ℝ) (i := j)).comp contDiff_snd

/-- Fixing the spatial vector `x`, `y ↦ concatEuclidean x y` is `1`-Lipschitz. -/
theorem lipschitzWith_one_concatEuclidean_right {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    LipschitzWith 1
      (concatEuclidean x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + n))) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, concatEuclidean_sub, sub_self]
    have hsq : ‖concatEuclidean (0 : EuclideanSpace ℝ (Fin m)) (y₁ - y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
      rw [norm_concatEuclidean_sq, norm_zero, sq, zero_mul, zero_add]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.le)

private lemma lipschitzWith_concatEuclidean_eucl {d m n : ℕ} {K₁ K₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    LipschitzWith (Real.toNNReal (Real.sqrt ((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2)))
      (fun z ↦ concatEuclidean (f z) (g z)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _), concatEuclidean_sub]
  have hf_sq : ‖f z₁ - f z₂‖ ^ 2 ≤ ((K₁ : ℝ) * dist z₁ z₂) ^ 2 := by
    have h := hf.dist_le_mul z₁ z₂; rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hg_sq : ‖g z₁ - g z₂‖ ^ 2 ≤ ((K₂ : ℝ) * dist z₁ z₂) ^ 2 := by
    have h := hg.dist_le_mul z₁ z₂; rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum_sq :
      ‖concatEuclidean (f z₁ - f z₂) (g z₁ - g z₂)‖ ^ 2 ≤
        (Real.sqrt ((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * dist z₁ z₂) ^ 2 := by
    rw [norm_concatEuclidean_sq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith [show ((K₁ : ℝ) * dist z₁ z₂) ^ 2 + ((K₂ : ℝ) * dist z₁ z₂) ^ 2 =
      ((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * dist z₁ z₂ ^ 2 by ring]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsum_sq)

/-- Frobenius norm `√(∑ i, ∑ j, (W i j) ^ 2)` of a real matrix `W`, bundled in `ℝ≥0`. -/
noncomputable def matrixFrobNNNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (∑ i, ∑ j, (W i j) ^ 2))

theorem matrixFrobNNNorm_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobNNNorm W = Real.toNNReal (Real.sqrt (∑ i, ∑ j, (W i j) ^ 2)) := by rfl

@[simp, grind =]
theorem coe_matrixFrobNNNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixFrobNNNorm W : ℝ) = Real.sqrt (∑ i, ∑ j, (W i j) ^ 2) :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

/-- Fully connected sinusoidal layer `v ↦ sin(W v + b)` on Euclidean spaces. -/
noncomputable def sinAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) :
    EuclideanSpace ℝ (Fin out) :=
  WithLp.toLp 2 (fun i ↦ Real.sin ((W *ᵥ v.ofLp) i + b i))

theorem sinAffineLayer_def {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) :
    sinAffineLayer W b v = WithLp.toLp 2 (fun i ↦ Real.sin ((W *ᵥ v.ofLp) i + b i)) := by rfl

@[simp, grind =]
theorem sinAffineLayer_apply {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) (i : Fin out) :
    sinAffineLayer W b v i = Real.sin ((W *ᵥ v.ofLp) i + b i) := by rfl

/-- Fully connected linear-affine output layer `v ↦ W v + b` on Euclidean spaces. -/
noncomputable def linAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) :
    EuclideanSpace ℝ (Fin out) :=
  WithLp.toLp 2 (fun i ↦ (W *ᵥ v.ofLp) i + b i)

theorem linAffineLayer_def {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) :
    linAffineLayer W b v = WithLp.toLp 2 (fun i ↦ (W *ᵥ v.ofLp) i + b i) := by rfl

@[simp, grind =]
theorem linAffineLayer_apply {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (v : EuclideanSpace ℝ (Fin inp)) (i : Fin out) :
    linAffineLayer W b v i = (W *ᵥ v.ofLp) i + b i := by rfl

private lemma contDiff_mulVec_coord {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (i : Fin out) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin inp) ↦ (W *ᵥ v.ofLp) i + b i) := by
  have hsum : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin inp) ↦ ∑ j : Fin inp, W i j * v j) :=
    ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_piLp_apply (p := 2) (E := fun _ : Fin inp ↦ ℝ) (i := j))
  simpa [Matrix.mulVec, dotProduct] using hsum.add contDiff_const

/-- `C^∞` smoothness of a linear-affine layer `linAffineLayer W b`. -/
theorem contDiff_linAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) : ContDiff ℝ ⊤ (linAffineLayer W b) :=
  (contDiff_piLp 2).mpr fun i ↦ contDiff_mulVec_coord W b i

/-- `C^∞` smoothness of a sinusoidal affine layer `sinAffineLayer W b`. -/
theorem contDiff_sinAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) : ContDiff ℝ ⊤ (sinAffineLayer W b) :=
  (contDiff_piLp 2).mpr fun i ↦ Real.contDiff_sin.comp (contDiff_mulVec_coord W b i)

private lemma norm_linAffineLayer_sub_sq_le {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) (u v : EuclideanSpace ℝ (Fin inp)) :
    ‖linAffineLayer W b u - linAffineLayer W b v‖ ^ 2 ≤
      (matrixFrobNNNorm W * dist u v) ^ 2 := by
  have hW_nonneg : 0 ≤ ∑ i : Fin out, ∑ j : Fin inp, (W i j) ^ 2 := by positivity
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, coe_matrixFrobNNNorm, Real.sq_sqrt hW_nonneg,
    dist_eq_norm, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : (linAffineLayer W b u - linAffineLayer W b v) i =
      ∑ j : Fin inp, W i j * (u j - v j) := by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [Real.norm_eq_abs, sq_abs, hcoord]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ W i j) (fun j ↦ u j - v j)

/-- A linear-affine layer `linAffineLayer W b` is `(matrixFrobNNNorm W)`-Lipschitz. -/
theorem lipschitzWith_linAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) : LipschitzWith (matrixFrobNNNorm W) (linAffineLayer W b) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
      (by simpa [sq] using norm_linAffineLayer_sub_sq_le W b u v)

/-- A sinusoidal affine layer `sinAffineLayer W b` is `(matrixFrobNNNorm W)`-Lipschitz. -/
theorem lipschitzWith_sinAffineLayer {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ)
    (b : EuclideanSpace ℝ (Fin out)) : LipschitzWith (matrixFrobNNNorm W) (sinAffineLayer W b) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm]
    have hle_lin : ‖sinAffineLayer W b u - sinAffineLayer W b v‖ ^ 2 ≤
        ‖linAffineLayer W b u - linAffineLayer W b v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsin : |Real.sin ((W *ᵥ u.ofLp) i + b i) - Real.sin ((W *ᵥ v.ofLp) i + b i)| ≤
          |((W *ᵥ u.ofLp) i + b i) - ((W *ᵥ v.ofLp) i + b i)| := by
        simpa [Real.dist_eq] using
          Real.lipschitzWith_sin.dist_le_mul ((W *ᵥ u.ofLp) i + b i) ((W *ᵥ v.ofLp) i + b i)
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
      (by simpa [sq] using hle_lin.trans (norm_linAffineLayer_sub_sq_le W b u v))

private lemma contDiff_sinAffine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out))
    {f : E → EuclideanSpace ℝ (Fin inp)} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun x ↦ sinAffineLayer W b (f x)) :=
  (contDiff_sinAffineLayer W b).comp hf

private lemma contDiff_linAffine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {inp out : ℕ} (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out))
    {f : E → EuclideanSpace ℝ (Fin inp)} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun x ↦ linAffineLayer W b (f x)) :=
  (contDiff_linAffineLayer W b).comp hf

private lemma contDiff_concatEuclidean_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : E → EuclideanSpace ℝ (Fin m)} {g : E → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x ↦ concatEuclidean (f x) (g x)) :=
  contDiff_concatEuclidean.comp (hf.prodMk hg)

private lemma continuous_concatEuclidean_comp {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} {g : X → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ concatEuclidean (f x) (g x)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    Fin.addCases
      (fun i ↦ by simp only [Fin.append_left]; exact (PiLp.continuous_apply 2 _ i).comp hf)
      (fun j ↦ by simp only [Fin.append_right]; exact (PiLp.continuous_apply 2 _ j).comp hg) k

private lemma continuous_mulVec_coord {X : Type*} [TopologicalSpace X] {inp out : ℕ}
    (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out))
    {f : X → EuclideanSpace ℝ (Fin inp)} (hf : Continuous f) (i : Fin out) :
    Continuous (fun x ↦ (W *ᵥ (f x).ofLp) i + b i) := by
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma continuous_sinAffine_comp {X : Type*} [TopologicalSpace X] {inp out : ℕ}
    (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out))
    {f : X → EuclideanSpace ℝ (Fin inp)} (hf : Continuous f) :
    Continuous (fun x ↦ sinAffineLayer W b (f x)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Real.continuous_sin.comp (continuous_mulVec_coord W b hf i)

private lemma continuous_linAffine_comp {X : Type*} [TopologicalSpace X] {inp out : ℕ}
    (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out))
    {f : X → EuclideanSpace ℝ (Fin inp)} (hf : Continuous f) :
    Continuous (fun x ↦ linAffineLayer W b (f x)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    continuous_mulVec_coord W b hf i

private lemma lipschitzWith_sinAffine_comp {d inp out : ℕ}
    (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out)) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin inp)} (hf : LipschitzWith K f) :
    LipschitzWith (matrixFrobNNNorm W * K) (fun z ↦ sinAffineLayer W b (f z)) :=
  (lipschitzWith_sinAffineLayer W b).comp hf

private lemma lipschitzWith_linAffine_comp {d inp out : ℕ}
    (W : Matrix (Fin out) (Fin inp) ℝ) (b : EuclideanSpace ℝ (Fin out)) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin inp)} (hf : LipschitzWith K f) :
    LipschitzWith (matrixFrobNNNorm W * K) (fun z ↦ linAffineLayer W b (f z)) :=
  (lipschitzWith_linAffineLayer W b).comp hf

/-! #### Standard Sinusoidal Meta-Auto-Decoder Network (`SinusoidalNet`) -/

/-- Parameter bundle of a standard fully connected sinusoidal Meta-Auto-Decoder network taking
concatenated spatial coordinates `x ∈ ℝ^{d_x}` and latent vectors `z ∈ ℝ^{d_z}` through one input
sine layer of width `W`, `L` hidden sine layers of width `W`, and a linear output layer of dimension
`d_u`. -/
@[ext]
structure SinusoidalNet (d_x d_z W L d_u : ℕ) where
  /-- Input weight matrix mapping `ℝ^{d_x + d_z}` to `ℝ^W`. -/
  wIn : Matrix (Fin W) (Fin (d_x + d_z)) ℝ
  /-- Input bias vector in `ℝ^W`. -/
  bIn : EuclideanSpace ℝ (Fin W)
  /-- Hidden-layer weight matrices mapping `ℝ^W` to `ℝ^W` across `L` hidden layers. -/
  wHid : Fin L → Matrix (Fin W) (Fin W) ℝ
  /-- Hidden-layer bias vectors in `ℝ^W` across `L` hidden layers. -/
  bHid : Fin L → EuclideanSpace ℝ (Fin W)
  /-- Output weight matrix mapping `ℝ^W` to `ℝ^{d_u}`. -/
  wOut : Matrix (Fin d_u) (Fin W) ℝ
  /-- Output bias vector in `ℝ^{d_u}`. -/
  bOut : EuclideanSpace ℝ (Fin d_u)

namespace SinusoidalNet

/-- Zero-parameterized default instance for `SinusoidalNet`. -/
noncomputable instance instInhabited {d_x d_z W L d_u : ℕ} :
    Inhabited (SinusoidalNet d_x d_z W L d_u) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

private lemma contDiff_foldl_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℕ} :
    ∀ (k : ℕ) (wH : Fin k → Matrix (Fin W) (Fin W) ℝ)
      (bH : Fin k → EuclideanSpace ℝ (Fin W)) {f : E → EuclideanSpace ℝ (Fin W)},
      ContDiff ℝ ⊤ f →
      ContDiff ℝ ⊤ (fun p ↦ Fin.foldl k (fun acc i ↦ sinAffineLayer (wH i) (bH i) acc) (f p))
  | 0, _, _, _, hf => hf
  | k + 1, wH, bH, _, hf => by
      simp only [Fin.foldl_succ_last]
      exact contDiff_sinAffine_comp (wH (Fin.last k)) (bH (Fin.last k))
        (contDiff_foldl_sin k (fun i ↦ wH i.castSucc) (fun i ↦ bH i.castSucc) hf)

private lemma lipschitzWith_foldl_sin {d W : ℕ} :
    ∀ (k : ℕ) (wH : Fin k → Matrix (Fin W) (Fin W) ℝ)
      (bH : Fin k → EuclideanSpace ℝ (Fin W)) {K : ℝ≥0}
      {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin W)},
      LipschitzWith K f →
      LipschitzWith ((∏ i : Fin k, matrixFrobNNNorm (wH i)) * K)
        (fun z ↦ Fin.foldl k (fun acc i ↦ sinAffineLayer (wH i) (bH i) acc) (f z))
  | 0, _, _, _, _, hf => by rw [Fin.prod_univ_zero, one_mul]; exact hf
  | k + 1, wH, bH, K, _, hf => by
      simp only [Fin.foldl_succ_last]
      have ih := lipschitzWith_foldl_sin k (fun i ↦ wH i.castSucc) (fun i ↦ bH i.castSucc) hf
      have hstep := lipschitzWith_sinAffine_comp (wH (Fin.last k)) (bH (Fin.last k)) ih
      have hmul : matrixFrobNNNorm (wH (Fin.last k)) *
          ((∏ i : Fin k, matrixFrobNNNorm (wH i.castSucc)) * K) =
          (∏ i : Fin (k + 1), matrixFrobNNNorm (wH i)) * K := by
        rw [Fin.prod_univ_castSucc, mul_comm _ (matrixFrobNNNorm (wH (Fin.last k))), mul_assoc]
      exact hmul ▸ hstep

/-- Forward evaluation `u_θ(x, z)` of a `SinusoidalNet` at spatial point `x` and latent vector
`z`. -/
noncomputable def eval {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    (x : EuclideanSpace ℝ (Fin d_x)) (z : EuclideanSpace ℝ (Fin d_z)) :
    EuclideanSpace ℝ (Fin d_u) :=
  linAffineLayer θ.wOut θ.bOut
    (Fin.foldl L (fun h i ↦ sinAffineLayer (θ.wHid i) (θ.bHid i) h)
      (sinAffineLayer θ.wIn θ.bIn (concatEuclidean x z)))

theorem eval_def {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    (x : EuclideanSpace ℝ (Fin d_x)) (z : EuclideanSpace ℝ (Fin d_z)) :
    θ.eval x z =
      linAffineLayer θ.wOut θ.bOut
        (Fin.foldl L (fun h i ↦ sinAffineLayer (θ.wHid i) (θ.bHid i) h)
          (sinAffineLayer θ.wIn θ.bIn (concatEuclidean x z))) := by rfl

/-- Joint `C^∞` smoothness of `(x, z) ↦ θ.eval x z` for every `SinusoidalNet`. -/
theorem contDiff_eval {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_z) ↦ θ.eval p.1 p.2) :=
  contDiff_linAffine_comp θ.wOut θ.bOut
    (contDiff_foldl_sin L θ.wHid θ.bHid
      (contDiff_sinAffine_comp θ.wIn θ.bIn contDiff_concatEuclidean))

private lemma continuous_foldl_sin {X : Type*} [TopologicalSpace X] {W : ℕ} :
    ∀ (k : ℕ) (wH : Fin k → Matrix (Fin W) (Fin W) ℝ)
      (bH : Fin k → EuclideanSpace ℝ (Fin W)) {f : X → EuclideanSpace ℝ (Fin W)},
      Continuous f →
      Continuous (fun x ↦ Fin.foldl k (fun acc i ↦ sinAffineLayer (wH i) (bH i) acc) (f x))
  | 0, _, _, _, hf => hf
  | k + 1, wH, bH, _, hf => by
      simp only [Fin.foldl_succ_last]
      exact continuous_sinAffine_comp (wH (Fin.last k)) (bH (Fin.last k))
        (continuous_foldl_sin k (fun i ↦ wH i.castSucc) (fun i ↦ bH i.castSucc) hf)

/-- Induced Meta-Auto-Decoder mapping `D_θ(z)(x) = u_θ(x, z)` from the latent space
`EuclideanSpace ℝ (Fin d_z)` into `C(Ω, EuclideanSpace ℝ (Fin d_u))`. -/
@[expose] noncomputable def decoder {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) :
    C(Ω, EuclideanSpace ℝ (Fin d_u)) :=
  ⟨fun x ↦ θ.eval x.1 z, by
    exact continuous_linAffine_comp θ.wOut θ.bOut
      (continuous_foldl_sin L θ.wHid θ.bHid
        (continuous_sinAffine_comp θ.wIn θ.bIn
          (continuous_concatEuclidean_comp continuous_subtype_val continuous_const)))⟩

theorem decoder_def {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) :
    θ.decoder Ω z = ⟨fun x ↦ θ.eval x.1 z, (θ.decoder Ω z).continuous⟩ := by rfl

@[simp, grind =]
theorem decoder_apply {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) (x : Ω) :
    θ.decoder Ω z x = θ.eval x.1 z := by rfl

/-- Explicit product-of-Frobenius-norms Lipschitz bound for `SinusoidalNet.decoder`. -/
noncomputable def lipConst {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u) : ℝ≥0 :=
  matrixFrobNNNorm θ.wOut * (∏ i : Fin L, matrixFrobNNNorm (θ.wHid i)) * matrixFrobNNNorm θ.wIn

theorem lipConst_def {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u) :
    θ.lipConst =
      matrixFrobNNNorm θ.wOut * (∏ i : Fin L, matrixFrobNNNorm (θ.wHid i)) *
        matrixFrobNNNorm θ.wIn := by rfl

/-- On any compact computational domain `Ω ⊆ ℝ^{d_x}`, the induced Banach-space decoder
`θ.decoder Ω : ℝ^{d_z} → C(Ω, ℝ^{d_u})` is `θ.lipConst`-Lipschitz. -/
theorem lipschitzWith_decoder {d_x d_z W L d_u : ℕ} (θ : SinusoidalNet d_x d_z W L d_u)
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} [CompactSpace Ω] :
    LipschitzWith θ.lipConst (θ.decoder Ω) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  have h1 : LipschitzWith (matrixFrobNNNorm θ.wIn)
      (fun z ↦ sinAffineLayer θ.wIn θ.bIn (concatEuclidean x.1 z)) := by
    have h := lipschitzWith_sinAffine_comp θ.wIn θ.bIn
      (lipschitzWith_one_concatEuclidean_right (n := d_z) x.1)
    rwa [mul_one] at h
  have h2 := lipschitzWith_foldl_sin L θ.wHid θ.bHid h1
  have h3 := lipschitzWith_linAffine_comp θ.wOut θ.bOut h2
  have hpt : LipschitzWith θ.lipConst (fun z ↦ θ.eval x.1 z) := by
    rw [lipConst_def, mul_assoc]; exact h3
  exact hpt.dist_le_mul z₁ z₂

/-- Total number of scalar weight and bias parameters in `SinusoidalNet d_x d_z W L d_u`. -/
def paramCount (d_x d_z W L d_u : ℕ) : ℕ :=
  ((d_x + d_z) * W + W) + L * (W * W + W) + (W * d_u + d_u)

theorem paramCount_def (d_x d_z W L d_u : ℕ) :
    paramCount d_x d_z W L d_u = ((d_x + d_z) * W + W) + L * (W * W + W) + (W * d_u + d_u) := by rfl

end SinusoidalNet

/-! #### Inserting-Latent Sinusoidal Meta-Auto-Decoder Network (`SinusoidalILNet`) -/

/-- Parameter bundle of the 7-layer inserting-latent (`MAD-IL`) sinusoidal network architecture:
four sine layers `(d_x + d_z) → W → W → W → W_mid`, skip concatenation with `(x, z)` into
`ℝ^{W_mid + (d_x + d_z)}`, two sine layers `(W_mid + (d_x + d_z)) → W → W`, and a linear output
layer `W → d_u`. -/
@[ext]
structure SinusoidalILNet (d_x d_z W W_mid d_u : ℕ) where
  /-- First fully connected weight matrix `(d_x + d_z) → W`. -/
  w1 : Matrix (Fin W) (Fin (d_x + d_z)) ℝ
  /-- First bias vector in `ℝ^W`. -/
  b1 : EuclideanSpace ℝ (Fin W)
  /-- Second fully connected weight matrix `W → W`. -/
  w2 : Matrix (Fin W) (Fin W) ℝ
  /-- Second bias vector in `ℝ^W`. -/
  b2 : EuclideanSpace ℝ (Fin W)
  /-- Third fully connected weight matrix `W → W`. -/
  w3 : Matrix (Fin W) (Fin W) ℝ
  /-- Third bias vector in `ℝ^W`. -/
  b3 : EuclideanSpace ℝ (Fin W)
  /-- Fourth fully connected weight matrix `W → W_mid` prior to latent re-insertion. -/
  w4 : Matrix (Fin W_mid) (Fin W) ℝ
  /-- Fourth bias vector in `ℝ^{W_mid}`. -/
  b4 : EuclideanSpace ℝ (Fin W_mid)
  /-- Fifth fully connected weight matrix `(W_mid + (d_x + d_z)) → W` after skip concatenation. -/
  w5 : Matrix (Fin W) (Fin (W_mid + (d_x + d_z))) ℝ
  /-- Fifth bias vector in `ℝ^W`. -/
  b5 : EuclideanSpace ℝ (Fin W)
  /-- Sixth fully connected weight matrix `W → W`. -/
  w6 : Matrix (Fin W) (Fin W) ℝ
  /-- Sixth bias vector in `ℝ^W`. -/
  b6 : EuclideanSpace ℝ (Fin W)
  /-- Seventh (linear output) weight matrix `W → d_u`. -/
  wOut : Matrix (Fin d_u) (Fin W) ℝ
  /-- Seventh (linear output) bias vector in `ℝ^{d_u}`. -/
  bOut : EuclideanSpace ℝ (Fin d_u)

namespace SinusoidalILNet

/-- Zero-parameterized default instance for `SinusoidalILNet`. -/
noncomputable instance instInhabited {d_x d_z W W_mid d_u : ℕ} :
    Inhabited (SinusoidalILNet d_x d_z W W_mid d_u) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Forward evaluation `u_θ(x, z)` of the 7-layer inserting-latent network `SinusoidalILNet`. -/
noncomputable def eval {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    (x : EuclideanSpace ℝ (Fin d_x)) (z : EuclideanSpace ℝ (Fin d_z)) :
    EuclideanSpace ℝ (Fin d_u) :=
  let xz := concatEuclidean x z
  let h4 := sinAffineLayer θ.w4 θ.b4
    (sinAffineLayer θ.w3 θ.b3 (sinAffineLayer θ.w2 θ.b2 (sinAffineLayer θ.w1 θ.b1 xz)))
  linAffineLayer θ.wOut θ.bOut
    (sinAffineLayer θ.w6 θ.b6 (sinAffineLayer θ.w5 θ.b5 (concatEuclidean h4 xz)))

theorem eval_def {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    (x : EuclideanSpace ℝ (Fin d_x)) (z : EuclideanSpace ℝ (Fin d_z)) :
    θ.eval x z =
      linAffineLayer θ.wOut θ.bOut
        (sinAffineLayer θ.w6 θ.b6
          (sinAffineLayer θ.w5 θ.b5
            (concatEuclidean
              (sinAffineLayer θ.w4 θ.b4
                (sinAffineLayer θ.w3 θ.b3
                  (sinAffineLayer θ.w2 θ.b2
                    (sinAffineLayer θ.w1 θ.b1 (concatEuclidean x z)))))
              (concatEuclidean x z)))) := by rfl

/-- Joint `C^∞` smoothness of `(x, z) ↦ θ.eval x z` for every `SinusoidalILNet`. -/
theorem contDiff_eval {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_z) ↦ θ.eval p.1 p.2) := by
  have hxz := contDiff_concatEuclidean (m := d_x) (n := d_z)
  have h4 := contDiff_sinAffine_comp θ.w4 θ.b4
    (contDiff_sinAffine_comp θ.w3 θ.b3
      (contDiff_sinAffine_comp θ.w2 θ.b2
        (contDiff_sinAffine_comp θ.w1 θ.b1 hxz)))
  exact contDiff_linAffine_comp θ.wOut θ.bOut
    (contDiff_sinAffine_comp θ.w6 θ.b6
      (contDiff_sinAffine_comp θ.w5 θ.b5
        (contDiff_concatEuclidean_comp h4 hxz)))

/-- Induced Meta-Auto-Decoder mapping `D_θ(z)(x) = u_θ(x, z)` for `SinusoidalILNet`. -/
@[expose] noncomputable def decoder {d_x d_z W W_mid d_u : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) :
    C(Ω, EuclideanSpace ℝ (Fin d_u)) :=
  ⟨fun x ↦ θ.eval x.1 z, by
    have hxz : Continuous (fun x : Ω ↦ concatEuclidean x.1 z) :=
      continuous_concatEuclidean_comp continuous_subtype_val continuous_const
    have h4 := continuous_sinAffine_comp θ.w4 θ.b4
      (continuous_sinAffine_comp θ.w3 θ.b3
        (continuous_sinAffine_comp θ.w2 θ.b2
          (continuous_sinAffine_comp θ.w1 θ.b1 hxz)))
    exact continuous_linAffine_comp θ.wOut θ.bOut
      (continuous_sinAffine_comp θ.w6 θ.b6
        (continuous_sinAffine_comp θ.w5 θ.b5
          (continuous_concatEuclidean_comp h4 hxz)))⟩

theorem decoder_def {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) :
    θ.decoder Ω z = ⟨fun x ↦ θ.eval x.1 z, (θ.decoder Ω z).continuous⟩ := by rfl

@[simp, grind =]
theorem decoder_apply {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (z : EuclideanSpace ℝ (Fin d_z)) (x : Ω) :
    θ.decoder Ω z x = θ.eval x.1 z := by rfl

/-- Explicit Lipschitz constant for `SinusoidalILNet.decoder`, accounting for both the four-layer
branch and the direct skip concatenation at layer 5. -/
noncomputable def lipConst {d_x d_z W W_mid d_u : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid d_u) : ℝ≥0 :=
  let l4 : ℝ≥0 :=
    matrixFrobNNNorm θ.w4 *
      (matrixFrobNNNorm θ.w3 * (matrixFrobNNNorm θ.w2 * matrixFrobNNNorm θ.w1))
  matrixFrobNNNorm θ.wOut *
    (matrixFrobNNNorm θ.w6 *
      (matrixFrobNNNorm θ.w5 * Real.toNNReal (Real.sqrt ((l4 : ℝ) ^ 2 + 1))))

theorem lipConst_def {d_x d_z W W_mid d_u : ℕ} (θ : SinusoidalILNet d_x d_z W W_mid d_u) :
    θ.lipConst =
      let l4 : ℝ≥0 :=
        matrixFrobNNNorm θ.w4 *
          (matrixFrobNNNorm θ.w3 * (matrixFrobNNNorm θ.w2 * matrixFrobNNNorm θ.w1))
      matrixFrobNNNorm θ.wOut *
        (matrixFrobNNNorm θ.w6 *
          (matrixFrobNNNorm θ.w5 * Real.toNNReal (Real.sqrt ((l4 : ℝ) ^ 2 + 1)))) := by rfl

/-- On any compact computational domain `Ω ⊆ ℝ^{d_x}`, the inserting-latent Banach-space decoder
`θ.decoder Ω : ℝ^{d_z} → C(Ω, ℝ^{d_u})` is `θ.lipConst`-Lipschitz. -/
theorem lipschitzWith_decoder {d_x d_z W W_mid d_u : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid d_u)
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} [CompactSpace Ω] :
    LipschitzWith θ.lipConst (θ.decoder Ω) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  have hxz : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin d_z) ↦ concatEuclidean x.1 z) :=
    lipschitzWith_one_concatEuclidean_right (n := d_z) x.1
  have h1 : LipschitzWith (matrixFrobNNNorm θ.w1)
      (fun z ↦ sinAffineLayer θ.w1 θ.b1 (concatEuclidean x.1 z)) := by
    have h := lipschitzWith_sinAffine_comp θ.w1 θ.b1 hxz
    rwa [mul_one] at h
  have h4 := lipschitzWith_sinAffine_comp θ.w4 θ.b4
    (lipschitzWith_sinAffine_comp θ.w3 θ.b3
      (lipschitzWith_sinAffine_comp θ.w2 θ.b2 h1))
  have hskip : LipschitzWith
      (Real.toNNReal (Real.sqrt (((matrixFrobNNNorm θ.w4 *
        (matrixFrobNNNorm θ.w3 * (matrixFrobNNNorm θ.w2 * matrixFrobNNNorm θ.w1)) : ℝ≥0) : ℝ) ^ 2 +
          1)))
      (fun z ↦ concatEuclidean
        (sinAffineLayer θ.w4 θ.b4
          (sinAffineLayer θ.w3 θ.b3
            (sinAffineLayer θ.w2 θ.b2 (sinAffineLayer θ.w1 θ.b1 (concatEuclidean x.1 z)))))
        (concatEuclidean x.1 z)) := by
    have h := lipschitzWith_concatEuclidean_eucl h4 hxz
    rwa [NNReal.coe_one, one_pow] at h
  have hout := lipschitzWith_linAffine_comp θ.wOut θ.bOut
    (lipschitzWith_sinAffine_comp θ.w6 θ.b6
      (lipschitzWith_sinAffine_comp θ.w5 θ.b5 hskip))
  exact hout.dist_le_mul z₁ z₂

/-- Total number of scalar weight and bias parameters in `SinusoidalILNet d_x d_z W W_mid d_u`. -/
def paramCount (d_x d_z W W_mid d_u : ℕ) : ℕ :=
  ((d_x + d_z) * W + W) + 2 * (W * W + W) + (W * W_mid + W_mid) +
    ((W_mid + (d_x + d_z)) * W + W) + (W * W + W) + (W * d_u + d_u)

theorem paramCount_def (d_x d_z W W_mid d_u : ℕ) :
    paramCount d_x d_z W W_mid d_u =
      ((d_x + d_z) * W + W) + 2 * (W * W + W) + (W * W_mid + W_mid) +
        ((W_mid + (d_x + d_z)) * W + W) + (W * W + W) + (W * d_u + d_u) := by rfl

end SinusoidalILNet

/-! #### Explicit Scalar Parameter-Flattening Equivalences and Parameter-Count Reduction -/

/-- Explicit bijection flattening `SinusoidalNet d_x d_z W L d_u` onto
`Fin (SinusoidalNet.paramCount d_x d_z W L d_u) → ℝ`, certifying `SinusoidalNet.paramCount` as the
exact scalar parameter count. -/
def SinusoidalNet.flattenEquiv {d_x d_z W L d_u : ℕ} :
    SinusoidalNet d_x d_z W L d_u ≃ (Fin (SinusoidalNet.paramCount d_x d_z W L d_u) → ℝ) :=
  let vecCat (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃ (Fin (a + b) → ℝ) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) ℝ).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℝ))
  let layerEq (inp out : ℕ) :
      (Matrix (Fin out) (Fin inp) ℝ × EuclideanSpace ℝ (Fin out)) ≃ (Fin (inp * out + out) → ℝ) :=
    let matEq := Matrix.of.symm.trans <| (Equiv.curry (Fin out) (Fin inp) ℝ).symm.trans <|
      (Equiv.arrowCongr (Equiv.prodComm (Fin out) (Fin inp)) (Equiv.refl ℝ)).trans <|
        Equiv.arrowCongr finProdFinEquiv (Equiv.refl ℝ)
    (Equiv.prodCongr matEq (WithLp.equiv 2 (Fin out → ℝ))).trans (vecCat (inp * out) out)
  let structEquiv :
      SinusoidalNet d_x d_z W L d_u ≃
        (((Matrix (Fin W) (Fin (d_x + d_z)) ℝ × EuclideanSpace ℝ (Fin W)) ×
            (Fin L → Matrix (Fin W) (Fin W) ℝ × EuclideanSpace ℝ (Fin W))) ×
          (Matrix (Fin d_u) (Fin W) ℝ × EuclideanSpace ℝ (Fin d_u))) :=
    { toFun := fun θ ↦ (((θ.wIn, θ.bIn), fun i ↦ (θ.wHid i, θ.bHid i)), (θ.wOut, θ.bOut))
      invFun := fun p ↦
        ⟨p.1.1.1, p.1.1.2, fun i ↦ (p.1.2 i).1, fun i ↦ (p.1.2 i).2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let hidEquiv := (Equiv.piCongrRight fun _ : Fin L ↦ layerEq W W).trans
    ((Equiv.curry (Fin L) (Fin (W * W + W)) ℝ).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ℝ)))
  structEquiv.trans <|
    (Equiv.prodCongr
      ((Equiv.prodCongr (layerEq (d_x + d_z) W) hidEquiv).trans
        (vecCat ((d_x + d_z) * W + W) (L * (W * W + W))))
      (layerEq W d_u)).trans
      (vecCat (((d_x + d_z) * W + W) + L * (W * W + W)) (W * d_u + d_u))

/-- Explicit bijection flattening `SinusoidalILNet d_x d_z W W_mid d_u` onto
`Fin (SinusoidalILNet.paramCount d_x d_z W W_mid d_u) → ℝ`, certifying `SinusoidalILNet.paramCount`
as the exact scalar parameter count. -/
def SinusoidalILNet.flattenEquiv {d_x d_z W W_mid d_u : ℕ} :
    SinusoidalILNet d_x d_z W W_mid d_u ≃
      (Fin (SinusoidalILNet.paramCount d_x d_z W W_mid d_u) → ℝ) :=
  let vecCat (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃ (Fin (a + b) → ℝ) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) ℝ).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℝ))
  let layerEq (inp out : ℕ) :
      (Matrix (Fin out) (Fin inp) ℝ × EuclideanSpace ℝ (Fin out)) ≃ (Fin (inp * out + out) → ℝ) :=
    let matEq := Matrix.of.symm.trans <| (Equiv.curry (Fin out) (Fin inp) ℝ).symm.trans <|
      (Equiv.arrowCongr (Equiv.prodComm (Fin out) (Fin inp)) (Equiv.refl ℝ)).trans <|
        Equiv.arrowCongr finProdFinEquiv (Equiv.refl ℝ)
    (Equiv.prodCongr matEq (WithLp.equiv 2 (Fin out → ℝ))).trans (vecCat (inp * out) out)
  let L1 := Matrix (Fin W) (Fin (d_x + d_z)) ℝ × EuclideanSpace ℝ (Fin W)
  let LW := Matrix (Fin W) (Fin W) ℝ × EuclideanSpace ℝ (Fin W)
  let L4 := Matrix (Fin W_mid) (Fin W) ℝ × EuclideanSpace ℝ (Fin W_mid)
  let L5 := Matrix (Fin W) (Fin (W_mid + (d_x + d_z))) ℝ × EuclideanSpace ℝ (Fin W)
  let L7 := Matrix (Fin d_u) (Fin W) ℝ × EuclideanSpace ℝ (Fin d_u)
  let structEquiv :
      SinusoidalILNet d_x d_z W W_mid d_u ≃ (((((L1 × (LW × LW)) × L4) × L5) × LW) × L7) :=
    { toFun := fun θ ↦
        ((((((θ.w1, θ.b1), ((θ.w2, θ.b2), (θ.w3, θ.b3))), (θ.w4, θ.b4)), (θ.w5, θ.b5)),
          (θ.w6, θ.b6)), (θ.wOut, θ.bOut))
      invFun := fun p ↦
        ⟨p.1.1.1.1.1.1, p.1.1.1.1.1.2, p.1.1.1.1.2.1.1, p.1.1.1.1.2.1.2,
          p.1.1.1.1.2.2.1, p.1.1.1.1.2.2.2, p.1.1.1.2.1, p.1.1.1.2.2,
          p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv :=
        fun ⟨⟨⟨⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl }
  let e23 : (LW × LW) ≃ (Fin (2 * (W * W + W)) → ℝ) :=
    ((Equiv.prodCongr (layerEq W W) (layerEq W W)).trans
      (vecCat (W * W + W) (W * W + W))).trans
      (Equiv.arrowCongr (finCongr (by ring)) (Equiv.refl ℝ))
  let e123 := (Equiv.prodCongr (layerEq (d_x + d_z) W) e23).trans
    (vecCat ((d_x + d_z) * W + W) (2 * (W * W + W)))
  let e1234 := (Equiv.prodCongr e123 (layerEq W W_mid)).trans (vecCat _ (W * W_mid + W_mid))
  let e12345 := (Equiv.prodCongr e1234 (layerEq (W_mid + (d_x + d_z)) W)).trans
    (vecCat _ ((W_mid + (d_x + d_z)) * W + W))
  let e123456 := (Equiv.prodCongr e12345 (layerEq W W)).trans (vecCat _ (W * W + W))
  structEquiv.trans <| (Equiv.prodCongr e123456 (layerEq W d_u)).trans (vecCat _ (W * d_u + d_u))

/-- Exact additive parameter-count identity when `W_mid + (d_x + d_z) = W`: shrinking the fourth
hidden output from `W` to `W_mid` so that concatenating `(x, z)` restores width `W` saves
`(d_x + d_z) * (W + 1)` scalar parameters relative to the 7-layer (`L = 5`) standard network. -/
theorem sinusoidalILNet_paramCount_add {d_x d_z W W_mid d_u : ℕ}
    (hW : W_mid + (d_x + d_z) = W) :
    SinusoidalILNet.paramCount d_x d_z W W_mid d_u + (d_x + d_z) * (W + 1) =
      SinusoidalNet.paramCount d_x d_z W 5 d_u := by
  rw [SinusoidalILNet.paramCount_def, SinusoidalNet.paramCount_def, hW]; nlinarith

/-- Exact parameter-count reduction formula
`SinusoidalNet.paramCount d_x d_z W 5 d_u - SinusoidalILNet.paramCount d_x d_z W W_mid d_u =
(d_x + d_z) * (W + 1)` when `W_mid + (d_x + d_z) = W`. -/
theorem sinusoidalNet_paramCount_sub_sinusoidalILNet {d_x d_z W W_mid d_u : ℕ}
    (hW : W_mid + (d_x + d_z) = W) :
    SinusoidalNet.paramCount d_x d_z W 5 d_u -
        SinusoidalILNet.paramCount d_x d_z W W_mid d_u =
      (d_x + d_z) * (W + 1) := by
  rw [← sinusoidalILNet_paramCount_add hW, Nat.add_sub_cancel_left]

/-- Strict parameter-count reduction of the inserting-latent network `SinusoidalILNet` compared
with the 7-layer (`L = 5`) `SinusoidalNet` whenever `0 < d_x + d_z` and
`W_mid + (d_x + d_z) = W`. -/
theorem sinusoidalILNet_paramCount_lt {d_x d_z W W_mid d_u : ℕ}
    (hpos : 0 < d_x + d_z) (hW : W_mid + (d_x + d_z) = W) :
    SinusoidalILNet.paramCount d_x d_z W W_mid d_u <
      SinusoidalNet.paramCount d_x d_z W 5 d_u := by
  rw [← sinusoidalILNet_paramCount_add hW]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hpos (Nat.succ_pos W))

/-- Exact parameter count `91394` of the standard 7-layer (`L = 5`) Helmholtz `SinusoidalNet`
(`d_x = 2`, `d_z = 64`, `W = 128`, `d_u = 2`). -/
theorem sinusoidalNet_paramCount_helmholtz : SinusoidalNet.paramCount 2 64 128 5 2 = 91394 := by
  norm_num [SinusoidalNet.paramCount_def]

/-- Exact parameter count `82880` of the 7-layer inserting-latent Helmholtz `SinusoidalILNet`
(`d_x = 2`, `d_z = 64`, `W = 128`, `W_mid = 62`, `d_u = 2`). -/
theorem sinusoidalILNet_paramCount_helmholtz :
    SinusoidalILNet.paramCount 2 64 128 62 2 = 82880 := by
  norm_num [SinusoidalILNet.paramCount_def]

/-! #### Concrete Non-Constant Helmholtz Network Witnesses -/

/-- Concrete non-constant 7-layer (`L = 5`) `SinusoidalNet` at the Helmholtz dimensions
`(d_x = 2, d_z = 64, W = 128, L = 5, d_u = 2)` propagating both spatial coordinate `x 0` and
latent coordinate `z 0` to distinct output channels. -/
@[expose] noncomputable def helmholtzSinusoidalNet : SinusoidalNet 2 64 128 5 2 where
  wIn := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) then 1 else 0
  bIn := 0
  wHid := fun _ ↦ Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  bHid := fun _ ↦ 0
  wOut := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  bOut := 0

/-- Concrete non-constant 7-layer inserting-latent `SinusoidalILNet` at the Helmholtz dimensions
`(d_x = 2, d_z = 64, W = 128, W_mid = 62, d_u = 2)`, propagating `x 0` through the four-layer
trunk and `z 0` through the middle-layer latent skip concatenation at index `62 + 2 = 64`. -/
@[expose] noncomputable def helmholtzSinusoidalILNet : SinusoidalILNet 2 64 128 62 2 where
  w1 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) then 1 else 0
  b1 := 0
  w2 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  b2 := 0
  w3 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  b3 := 0
  w4 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  b4 := 0
  w5 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 64) then 1 else 0
  b5 := 0
  w6 := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  b6 := 0
  wOut := Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  bOut := 0

private def twoChannelPassMatrix (m n c₀ c₁ : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = c₀) ∨ (i.1 = 1 ∧ j.1 = c₁) then 1 else 0

private lemma mulVec_twoChannel_zero (m n c₀ c₁ : ℕ) (v : Fin n → ℝ) (hc₀ : c₀ < n) :
    (twoChannelPassMatrix (m + 2) n c₀ c₁ *ᵥ v) 0 = v ⟨c₀, hc₀⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨c₀, hc₀⟩]
  · simp [twoChannelPassMatrix]
  · intro j _ hj
    have hjv : j.1 ≠ c₀ := fun h ↦ hj (Fin.ext h)
    simp [twoChannelPassMatrix, hjv]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma mulVec_twoChannel_one (m n c₀ c₁ : ℕ) (v : Fin n → ℝ) (hc₁ : c₁ < n) :
    (twoChannelPassMatrix (m + 2) n c₀ c₁ *ᵥ v) 1 = v ⟨c₁, hc₁⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨c₁, hc₁⟩]
  · simp [twoChannelPassMatrix]
  · intro j _ hj
    have hjv : j.1 ≠ c₁ := fun h ↦ hj (Fin.ext h)
    simp [twoChannelPassMatrix, hjv]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sinAffineLayer_twoChannel_zero (m n c₀ c₁ : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (hc₀ : c₀ < n) :
    sinAffineLayer (twoChannelPassMatrix (m + 2) n c₀ c₁) 0 v 0 = Real.sin (v ⟨c₀, hc₀⟩) := by
  simp [sinAffineLayer_apply, mulVec_twoChannel_zero m n c₀ c₁ v.ofLp hc₀]

private lemma sinAffineLayer_twoChannel_one (m n c₀ c₁ : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (hc₁ : c₁ < n) :
    sinAffineLayer (twoChannelPassMatrix (m + 2) n c₀ c₁) 0 v 1 = Real.sin (v ⟨c₁, hc₁⟩) := by
  simp [sinAffineLayer_apply, mulVec_twoChannel_one m n c₀ c₁ v.ofLp hc₁]

private lemma iterate_sin_pos :
    ∀ (k : ℕ) {t : ℝ}, 0 < t → t ≤ Real.pi / 2 → 0 < Real.sin^[k] t ∧ Real.sin^[k] t ≤ Real.pi / 2
  | 0, _, ht0, htle => ⟨ht0, htle⟩
  | k + 1, _, ht0, htle => by
      obtain ⟨ih0, _⟩ := iterate_sin_pos k ht0 htle
      rw [Function.iterate_succ_apply']
      exact ⟨Real.sin_pos_of_pos_of_lt_pi ih0 (by linarith [Real.pi_pos]),
        (Real.sin_le_one _).trans (by linarith [Real.pi_gt_three])⟩

private noncomputable def unitVecZero (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i.1 = 0 then 1 else 0

/-- Exact two-channel coordinate evaluation of `helmholtzSinusoidalNet`: channel `0` computes
`Real.sin^[6] (x 0)` and channel `1` computes `Real.sin^[6] (z 0)`. -/
theorem helmholtzSinusoidalNet_eval (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 64)) :
    helmholtzSinusoidalNet.eval x z 0 = Real.sin^[6] (x 0) ∧
      helmholtzSinusoidalNet.eval x z 1 = Real.sin^[6] (z 0) := by
  have hhid : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 128)),
      (Fin.foldl k (fun acc _ ↦
        sinAffineLayer (twoChannelPassMatrix 128 128 0 1) 0 acc) v) 0 = Real.sin^[k] (v 0) ∧
      (Fin.foldl k (fun acc _ ↦
        sinAffineLayer (twoChannelPassMatrix 128 128 0 1) 0 acc) v) 1 = Real.sin^[k] (v 1) := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.foldl_succ_last, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(sinAffineLayer_twoChannel_zero 126 128 0 1 _ (by decide)).trans
          (congr_arg Real.sin ih.1),
        (sinAffineLayer_twoChannel_one 126 128 0 1 _ (by decide)).trans
          (congr_arg Real.sin ih.2)⟩
  let v₀ := sinAffineLayer (twoChannelPassMatrix 128 66 0 2) 0 (concatEuclidean x z)
  have hv₀0 : v₀ 0 = Real.sin (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 66 0 2 _ (by decide)).trans
      (congr_arg Real.sin (concatEuclidean_castAdd x z 0))
  have hv₀1 : v₀ 1 = Real.sin (z 0) :=
    (sinAffineLayer_twoChannel_one 126 66 0 2 _ (by decide)).trans
      (congr_arg Real.sin (concatEuclidean_natAdd x z 0))
  obtain ⟨hf0, hf1⟩ := hhid 5 v₀
  change (linAffineLayer (twoChannelPassMatrix 2 128 0 1) 0 _) 0 = _ ∧
    (linAffineLayer (twoChannelPassMatrix 2 128 0 1) 0 _) 1 = _
  simp only [linAffineLayer_apply, PiLp.zero_apply, add_zero]
  exact ⟨(mulVec_twoChannel_zero 0 128 0 1 _ (by decide)).trans
      (hf0.trans (by rw [hv₀0, ← Function.iterate_succ_apply])),
    (mulVec_twoChannel_one 0 128 0 1 _ (by decide)).trans
      (hf1.trans (by rw [hv₀1, ← Function.iterate_succ_apply]))⟩

/-- The concrete Helmholtz `SinusoidalNet` witness is genuinely non-constant in both the spatial
variable `x` and the latent variable `z`. -/
theorem helmholtzSinusoidalNet_nonconstant :
    (∃ (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 64)),
      helmholtzSinusoidalNet.eval x₁ z ≠ helmholtzSinusoidalNet.eval x₂ z) ∧
    (∃ (x : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : EuclideanSpace ℝ (Fin 64)),
      helmholtzSinusoidalNet.eval x z₁ ≠ helmholtzSinusoidalNet.eval x z₂) := by
  have hiter6 : 0 < Real.sin^[6] (1 : ℝ) :=
    (iterate_sin_pos 6 zero_lt_one (by linarith [Real.pi_gt_three])).1
  refine ⟨⟨unitVecZero 2, 0, 0, fun h ↦ ?_⟩, ⟨0, unitVecZero 64, 0, fun h ↦ ?_⟩⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [(helmholtzSinusoidalNet_eval _ _).1, (helmholtzSinusoidalNet_eval _ _).1] at h0
    change Real.sin^[6] (1 : ℝ) = Real.sin^[6] (0 : ℝ) at h0
    have hzero : Real.sin^[6] (0 : ℝ) = 0 := by simp
    linarith
  · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [(helmholtzSinusoidalNet_eval _ _).2, (helmholtzSinusoidalNet_eval _ _).2] at h1
    change Real.sin^[6] (1 : ℝ) = Real.sin^[6] (0 : ℝ) at h1
    have hzero : Real.sin^[6] (0 : ℝ) = 0 := by simp
    linarith

/-- Exact two-channel coordinate evaluation of `helmholtzSinusoidalILNet`: channel `0` computes
`Real.sin^[6] (x 0)` through the 6 sinusoidal layers and channel `1` computes `Real.sin^[2] (z 0)`
via the layer-5 latent skip concatenation. -/
theorem helmholtzSinusoidalILNet_eval (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 64)) :
    helmholtzSinusoidalILNet.eval x z 0 = Real.sin^[6] (x 0) ∧
      helmholtzSinusoidalILNet.eval x z 1 = Real.sin^[2] (z 0) := by
  let xz := concatEuclidean x z
  let h1 := sinAffineLayer (twoChannelPassMatrix 128 66 0 2) 0 xz
  let h2 := sinAffineLayer (twoChannelPassMatrix 128 128 0 1) 0 h1
  let h3 := sinAffineLayer (twoChannelPassMatrix 128 128 0 1) 0 h2
  let h4 := sinAffineLayer (twoChannelPassMatrix 62 128 0 1) 0 h3
  let h4Skip := concatEuclidean h4 xz
  let h5 := sinAffineLayer (twoChannelPassMatrix 128 128 0 64) 0 h4Skip
  let h6 := sinAffineLayer (twoChannelPassMatrix 128 128 0 1) 0 h5
  have hh1 : h1 0 = Real.sin (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 66 0 2 xz (by decide)).trans
      (congr_arg Real.sin (concatEuclidean_castAdd x z 0))
  have hh2 : h2 0 = Real.sin^[2] (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 128 0 1 h1 (by decide)).trans
      (by rw [show h1 ⟨0, by decide⟩ = h1 0 from rfl, hh1,
        Function.iterate_succ_apply', Function.iterate_one])
  have hh3 : h3 0 = Real.sin^[3] (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 128 0 1 h2 (by decide)).trans
      (by rw [show h2 ⟨0, by decide⟩ = h2 0 from rfl, hh2,
        ← Function.iterate_succ_apply' Real.sin])
  have hh4 : h4 0 = Real.sin^[4] (x 0) :=
    (sinAffineLayer_twoChannel_zero 60 128 0 1 h3 (by decide)).trans
      (by rw [show h3 ⟨0, by decide⟩ = h3 0 from rfl, hh3,
        ← Function.iterate_succ_apply' Real.sin])
  have hskip64 : h4Skip ⟨64, by decide⟩ = z 0 := by
    have hc : (⟨64, by decide⟩ : Fin (62 + (2 + 64))) = Fin.natAdd 62 ⟨2, by decide⟩ := rfl
    rw [hc, concatEuclidean_natAdd]; exact concatEuclidean_natAdd x z 0
  have hh50 : h5 0 = Real.sin^[5] (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 128 0 64 h4Skip (by decide)).trans
      (by rw [show h4Skip ⟨0, by decide⟩ = concatEuclidean h4 xz (Fin.castAdd 66 0) from rfl,
        concatEuclidean_castAdd, hh4, ← Function.iterate_succ_apply' Real.sin])
  have hh51 : h5 1 = Real.sin (z 0) :=
    (sinAffineLayer_twoChannel_one 126 128 0 64 h4Skip (by decide)).trans
      (congr_arg Real.sin hskip64)
  have hh60 : h6 0 = Real.sin^[6] (x 0) :=
    (sinAffineLayer_twoChannel_zero 126 128 0 1 h5 (by decide)).trans
      (by rw [show h5 ⟨0, by decide⟩ = h5 0 from rfl, hh50,
        ← Function.iterate_succ_apply' Real.sin])
  have hh61 : h6 1 = Real.sin^[2] (z 0) :=
    (sinAffineLayer_twoChannel_one 126 128 0 1 h5 (by decide)).trans
      (by rw [show h5 ⟨1, by decide⟩ = h5 1 from rfl, hh51,
        Function.iterate_succ_apply', Function.iterate_one])
  change (linAffineLayer (twoChannelPassMatrix 2 128 0 1) 0 h6) 0 = _ ∧
    (linAffineLayer (twoChannelPassMatrix 2 128 0 1) 0 h6) 1 = _
  simp only [linAffineLayer_apply, PiLp.zero_apply, add_zero]
  exact ⟨(mulVec_twoChannel_zero 0 128 0 1 h6.ofLp (by decide)).trans hh60,
    (mulVec_twoChannel_one 0 128 0 1 h6.ofLp (by decide)).trans hh61⟩

/-- The concrete Helmholtz inserting-latent `SinusoidalILNet` witness is genuinely non-constant in
both the spatial variable `x` and the skip-concatenated latent variable `z`. -/
theorem helmholtzSinusoidalILNet_nonconstant :
    (∃ (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 64)),
      helmholtzSinusoidalILNet.eval x₁ z ≠ helmholtzSinusoidalILNet.eval x₂ z) ∧
    (∃ (x : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : EuclideanSpace ℝ (Fin 64)),
      helmholtzSinusoidalILNet.eval x z₁ ≠ helmholtzSinusoidalILNet.eval x z₂) := by
  have hiter6 : 0 < Real.sin^[6] (1 : ℝ) :=
    (iterate_sin_pos 6 zero_lt_one (by linarith [Real.pi_gt_three])).1
  have hiter2 : 0 < Real.sin^[2] (1 : ℝ) :=
    (iterate_sin_pos 2 zero_lt_one (by linarith [Real.pi_gt_three])).1
  refine ⟨⟨unitVecZero 2, 0, 0, fun h ↦ ?_⟩, ⟨0, unitVecZero 64, 0, fun h ↦ ?_⟩⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [(helmholtzSinusoidalILNet_eval _ _).1, (helmholtzSinusoidalILNet_eval _ _).1] at h0
    change Real.sin^[6] (1 : ℝ) = Real.sin^[6] (0 : ℝ) at h0
    have hzero : Real.sin^[6] (0 : ℝ) = 0 := by simp
    linarith
  · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [(helmholtzSinusoidalILNet_eval _ _).2, (helmholtzSinusoidalILNet_eval _ _).2] at h1
    change Real.sin^[2] (1 : ℝ) = Real.sin^[2] (0 : ℝ) at h1
    have hzero : Real.sin^[2] (0 : ℝ) = 0 := by simp
    linarith

end Papers.arxiv_2302_08263
