module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2307_15489.FenchelDualSmoothing

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Smoothed Dual, Tikhonov Recovery, CTV Denoising, and FGP Convergence

Formalization of the Nesterov-smoothed dual (`\label{pro:smoothed_dual}`), Tikhonov primal
regularization and primal recovery (`\label{rem:regularization_dual_smoothing}`), constrained total
variation denoising (`\eqref{eq:ctv_denoising}`), and Fast Gradient Projection
(`\label{alg:fgp}`) $O(1 / k^2)$ convergence from Section 4.2.1 of Parzer, Kirisits, and Scherzer,
*Uncertainty Quantification for Scale-Space Blob Detection* (`arXiv:2307.15489v1`).

## Main declarations

* `Papers.«arxiv-2307.15489».smoothedDualObj`,
  `Papers.«arxiv-2307.15489».smoothedDualGrad`,
  `Papers.«arxiv-2307.15489».neg_tvUlogDualObj_eq_nesterovMaxObj`,
  `Papers.«arxiv-2307.15489».nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».convexOn_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».hasFDerivAt_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».hasLipschitzGrad_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».continuous_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».exists_isMinOn_smoothedDualObj`.
* `Papers.«arxiv-2307.15489».regTVULoGObj`,
  `Papers.«arxiv-2307.15489».strongConvexOn_regTVULoGObj`,
  `Papers.«arxiv-2307.15489».existsUnique_isMinOn_regTVULoGObj`,
  `Papers.«arxiv-2307.15489».strong_duality_regTVULoG_smoothedDual`,
  `Papers.«arxiv-2307.15489».primal_recovery_of_isMinOn_smoothedDualObj`,
  `Papers.«arxiv-2307.15489».preprintSmoothedDualObj`,
  `Papers.«arxiv-2307.15489».erratum_smoothedDual_preprint_ne`,
  `Papers.«arxiv-2307.15489».erratum_regTVULoG_inv_param_ne`.
* `Papers.«arxiv-2307.15489».discreteGrad2D`,
  `Papers.«arxiv-2307.15489».ctvDenoisingObj`,
  `Papers.«arxiv-2307.15489».regTVULoGObj_eq_smul_ctvDenoisingObj`,
  `Papers.«arxiv-2307.15489».strongConvexOn_ctvDenoisingObj`,
  `Papers.«arxiv-2307.15489».existsUnique_isMinOn_ctvDenoisingObj`,
  `Papers.«arxiv-2307.15489».existsUnique_isMinOn_ctvDenoising2D`.
* `Papers.«arxiv-2307.15489».proximalMap_erealIndicator_eq_of_isConvexProj`,
  `Papers.«arxiv-2307.15489».proximalMap_erealIndicator_unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».proxGradStep_erealIndicator_unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».fgpX`, `Papers.«arxiv-2307.15489».fgpY`,
  `Papers.«arxiv-2307.15489».fgpX_succ`, `Papers.«arxiv-2307.15489».fgpY_succ`,
  `Papers.«arxiv-2307.15489».fgp_sub_le`,
  `Papers.«arxiv-2307.15489».fgpDualX`, `Papers.«arxiv-2307.15489».fgpDualY`,
  `Papers.«arxiv-2307.15489».fgpDualX_eq_fgpX`, `Papers.«arxiv-2307.15489».fgpDualY_eq_fgpY`,
  `Papers.«arxiv-2307.15489».fgpDualX_succ`, `Papers.«arxiv-2307.15489».fgpDualY_succ`,
  `Papers.«arxiv-2307.15489».fgpDualX_mem_unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».smoothedDualObj_fgpDualX_sub_le`,
  `Papers.«arxiv-2307.15489».smoothedDualObj_fgpDualX_sub_le_exact`,
  `Papers.«arxiv-2307.15489».smoothedDualObj_fgpDualX_sub_le_tvUlogOp`.

## Source correspondence

`ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`):
`\eqref{eq:ctv_denoising}`, `\label{pro:smoothed_dual}` (`\eqref{eq:smoothed_dual}`),
`\label{alg:fgp}`, and `\label{rem:regularization_dual_smoothing}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Repaired Proposition 2, Repaired Remark 3, & CTV Denoising -/

section SmoothedDualAndRegularizedPrimal

private lemma convexOn_sum_norm_comp {κ : Type*} [Fintype κ] {H F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : H →L[ℝ] PiLp 2 (fun _ : κ ↦ F)) :
    ConvexOn ℝ Set.univ (fun u : H ↦ ∑ p : κ, ‖(D u) p‖) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  calc ‖a • (D u) p + b • (D v) p‖ ≤ ‖a • (D u) p‖ + ‖b • (D v) p‖ := norm_add_le _ _
    _ = a * ‖(D u) p‖ + b * ‖(D v) p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma eq_of_strongConvexOn_univ_discreteTube {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    {m : ℝ} {φ : EuclideanSpace ℝ ι → ℝ} (hm : 0 < m) (hsc : StrongConvexOn Set.univ m φ)
    {u₁ u₂ : EuclideanSpace ℝ ι} (hu₁ : u₁ ∈ discreteTube uLow uUpp)
    (hu₂ : u₂ ∈ discreteTube uLow uUpp) (h₁ : IsMinOn φ (discreteTube uLow uUpp) u₁)
    (h₂ : IsMinOn φ (discreteTube uLow uUpp) u₂) : u₁ = u₂ :=
  StrongConvexOn.eq_of_isMinOn ⟨convex_discreteTube uLow uUpp, fun _ _ _ _ _ _ ha hb hab ↦
    hsc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩ hm hu₁ hu₂ h₁ h₂

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Nesterov-smoothed TV-ULoG dual objective:
`(μ / 2) * (‖μ⁻¹ • A† v‖ ^ 2 - ‖-(μ⁻¹ • A† v) - tubeProj uLow uUpp (-(μ⁻¹ • A† v))‖ ^ 2)`. -/
noncomputable def smoothedDualObj (uLow uUpp : ι → ℝ) (μ : ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (μ / 2) * (‖μ⁻¹ • ContinuousLinearMap.adjoint A v‖ ^ 2 -
    ‖-(μ⁻¹ • ContinuousLinearMap.adjoint A v) -
      tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A v))‖ ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».smoothedDualObj`. -/
theorem smoothedDualObj_def (uLow uUpp : ι → ℝ) (μ : ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    smoothedDualObj A uLow uUpp μ v = (μ / 2) * (‖μ⁻¹ • ContinuousLinearMap.adjoint A v‖ ^ 2 -
      ‖-(μ⁻¹ • ContinuousLinearMap.adjoint A v) -
        tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A v))‖ ^ 2) := rfl

/-- Gradient field `v ↦ -A (tubeProj uLow uUpp (-(μ⁻¹ • A† v)))` of `smoothedDualObj`. -/
noncomputable def smoothedDualGrad (uLow uUpp : ι → ℝ) (μ : ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
  -A (tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A v)))

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».smoothedDualGrad`. -/
theorem smoothedDualGrad_def (uLow uUpp : ι → ℝ) (μ : ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : smoothedDualGrad A uLow uUpp μ v =
    -A (tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A v))) := rfl

/-- Negating `tvUlogDualObj A uLow uUpp v` turns the dual maximization into the generic Nesterov
max-objective with `B = -A†` and `C₂ = discreteTube uLow uUpp`. -/
theorem neg_tvUlogDualObj_eq_nesterovMaxObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : -tvUlogDualObj A uLow uUpp v =
      nesterovMaxObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) v := by
  rw [tvUlogDualObj_eq_neg_toReal_fenchelConjugate A h v, neg_neg,
    fenchelConjugate_phiTube_eq_sSup h, EReal.toReal_coe, nesterovMaxObj_def]
  congr 1; ext r; simp only [mem_image, neg_apply, inner_neg_right, inner_neg_left]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦ by rw [real_inner_comm]

/-- The Nesterov smoothing of `-tvUlogDualObj A uLow uUpp` equals `smoothedDualObj A uLow uUpp μ`.
-/
theorem nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ} (hμ : 0 < μ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) μ v =
      smoothedDualObj A uLow uUpp μ v := by
  rw [nesterovSmoothObj_eq_of_isConvexProj (-ContinuousLinearMap.adjoint A)
    (isConvexProj_discreteTube h) hμ v, smoothedDualObj_def]
  simp only [neg_apply, smul_neg, norm_neg]

/-- Global convexity of `smoothedDualObj A uLow uUpp μ` when `∀ i, uLow i ≤ uUpp i` and `0 < μ`. -/
theorem convexOn_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) : ConvexOn ℝ Set.univ (smoothedDualObj A uLow uUpp μ) := by
  rw [show smoothedDualObj A uLow uUpp μ =
      nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) μ from
    funext fun v ↦ (nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A h hμ v).symm]
  exact convexOn_nesterovSmoothObj (-ContinuousLinearMap.adjoint A)
    (isConvexProj_discreteTube h) hμ

/-- Fréchet differentiability of `smoothedDualObj A uLow uUpp μ` with gradient
`smoothedDualGrad`. -/
theorem hasFDerivAt_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    HasFDerivAt (smoothedDualObj A uLow uUpp μ)
      (innerSL ℝ (smoothedDualGrad A uLow uUpp μ v)) v := by
  rw [show smoothedDualObj A uLow uUpp μ =
      nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) μ from
    funext fun w ↦ (nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A h hμ w).symm]
  simpa only [map_neg, ContinuousLinearMap.adjoint_adjoint, neg_apply, smul_neg,
    smoothedDualGrad_def] using hasFDerivAt_nesterovSmoothObj (-ContinuousLinearMap.adjoint A)
    (isConvexProj_discreteTube h) hμ v

/-- `(‖A‖ ^ 2 / μ)`-Lipschitz gradient regularity of `smoothedDualObj A uLow uUpp μ`. -/
theorem hasLipschitzGrad_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2 / μ) (smoothedDualObj A uLow uUpp μ)
      (smoothedDualGrad A uLow uUpp μ) := by
  have heq : smoothedDualObj A uLow uUpp μ =
      nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) μ :=
    funext fun w ↦ (nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A h hμ w).symm
  have hgrad : smoothedDualGrad A uLow uUpp μ = fun v ↦ ContinuousLinearMap.adjoint
      (-ContinuousLinearMap.adjoint A)
      (tubeProj uLow uUpp (μ⁻¹ • (-ContinuousLinearMap.adjoint A) v)) := by
    ext v; simp [smoothedDualGrad_def]
  rw [heq, hgrad, ← show ‖-ContinuousLinearMap.adjoint A‖ ^ 2 / μ = ‖A‖ ^ 2 / μ by
    rw [norm_neg, LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]]
  exact hasLipschitzGrad_nesterovSmoothObj (-ContinuousLinearMap.adjoint A)
    (isConvexProj_discreteTube h) hμ

/-- Continuity of `smoothedDualObj A uLow uUpp μ` when `∀ i, uLow i ≤ uUpp i` and `0 < μ`. -/
theorem continuous_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) : Continuous (smoothedDualObj A uLow uUpp μ) :=
  (hasLipschitzGrad_smoothedDualObj A h hμ).continuous

/-- Existence of a minimizer `vBar ∈ unitBallFieldSet κ` of `smoothedDualObj A uLow uUpp μ` on
`unitBallFieldSet κ`. -/
theorem exists_isMinOn_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ vBar ∈ unitBallFieldSet κ,
      IsMinOn (smoothedDualObj A uLow uUpp μ) (unitBallFieldSet κ) vBar :=
  (isCompact_unitBallFieldSet κ).exists_isMinOn (nonempty_unitBallFieldSet κ)
    (continuous_smoothedDualObj A h hμ).continuousOn

end

/-- Tikhonov-regularized TV-ULoG objective `tvUlogObj A u + (μ / 2) * ‖u‖ ^ 2`. -/
noncomputable def regTVULoGObj {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (μ : ℝ) (u : H) : ℝ := tvUlogObj A u + (μ / 2) * ‖u‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».regTVULoGObj`. -/
theorem regTVULoGObj_def {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (μ : ℝ) (u : H) : regTVULoGObj A μ u = tvUlogObj A u + (μ / 2) * ‖u‖ ^ 2 := rfl

/-- `regTVULoGObj A μ` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_regTVULoGObj {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (μ : ℝ) : StrongConvexOn Set.univ μ (regTVULoGObj A μ) := by
  rw [strongConvexOn_iff_convex, show (fun u : H ↦ regTVULoGObj A μ u - μ / 2 * ‖u‖ ^ 2) =
    tvUlogObj A from by ext u; rw [regTVULoGObj_def]; ring]
  exact convexOn_tvUlogObj A

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Existence and uniqueness of a minimizer of `regTVULoGObj A μ` on `discreteTube uLow uUpp`
whenever `∀ i, uLow i ≤ uUpp i` and `0 < μ`. -/
theorem existsUnique_isMinOn_regTVULoGObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃! uBar, uBar ∈ discreteTube uLow uUpp ∧
      IsMinOn (regTVULoGObj A μ) (discreteTube uLow uUpp) uBar := by
  have hcont : Continuous (regTVULoGObj A μ) := by
    rw [show regTVULoGObj A μ = fun u ↦ tvUlogObj A u + (μ / 2) * ‖u‖ ^ 2 from
      funext (regTVULoGObj_def A μ)]
    exact (continuous_tvUlogObj A).add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨uBar, huBar, hmin⟩ := (isCompact_discreteTube uLow uUpp).exists_isMinOn
    (nonempty_discreteTube_iff.mpr h) hcont.continuousOn
  exact ⟨uBar, ⟨huBar, hmin⟩, fun u' ⟨hu', hmin'⟩ ↦ eq_of_strongConvexOn_univ_discreteTube hμ
    (strongConvexOn_regTVULoGObj A μ) hu' huBar hmin' hmin⟩

/-- Strong duality between Tikhonov-regularized primal TV-ULoG and smoothed dual TV-ULoG:
for `∀ i, uLow i ≤ uUpp i` and `0 < μ`, minimizing `regTVULoGObj A μ` over `discreteTube uLow uUpp`
is Fenchel-dual to minimizing `smoothedDualObj A uLow uUpp μ` over `unitBallFieldSet κ`. -/
theorem strong_duality_regTVULoG_smoothedDual {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ vBar ∈ unitBallFieldSet κ,
      IsMinOn (smoothedDualObj A uLow uUpp μ) (unitBallFieldSet κ) vBar ∧
      -sInf (regTVULoGObj A μ '' discreteTube uLow uUpp) =
        sInf (smoothedDualObj A uLow uUpp μ '' unitBallFieldSet κ) := by
  classical
  let f : EuclideanSpace ℝ ι → EReal :=
    fun u ↦ if u ∈ discreteTube uLow uUpp then (((μ / 2) * ‖u‖ ^ 2 : ℝ) : EReal) else ⊤
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2} :=
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := discreteTube uLow uUpp)
      (u := fun z ↦ (μ / 2) * ‖z‖ ^ 2)).mp ((TauCeti.convexOn_half_mul_norm_sq hμ.le).subset
      (subset_univ _) (convex_discreteTube uLow uUpp))
  have hf_conj : ∀ v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f
        (-ContinuousLinearMap.adjoint A v) = ((smoothedDualObj A uLow uUpp μ v : ℝ) : EReal) := by
    intro v; rw [← nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A h hμ v]
    have hgreat := isGreatest_nesterovSmoothObj_of_isConvexProj
      (-ContinuousLinearMap.adjoint A) (isConvexProj_discreteTube h) hμ v
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := hgreat.1; dsimp only at hw₀_eq
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun u ↦ ?_) ?_
    · by_cases hu : u ∈ discreteTube uLow uUpp
      · simp only [f, hu, ↓reduceIte, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hle := hgreat.2 ⟨u, hu, rfl⟩; dsimp only at hle
        rw [neg_apply, inner_neg_left] at hle; rwa [inner_neg_right, real_inner_comm]
      · dsimp only [f]; rw [ite_eq_right hu, EReal.sub_top]; exact bot_le
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f w₀
        (-ContinuousLinearMap.adjoint A v)
      dsimp only [f] at hsub; rw [ite_eq_left hw₀, innerₗ_apply_apply, ← EReal.coe_sub,
        inner_neg_right, real_inner_comm] at hsub
      rw [neg_apply, inner_neg_left] at hw₀_eq; rwa [hw₀_eq] at hsub
  obtain ⟨uMin, ⟨huMin, hmin_u⟩, -⟩ := existsUnique_isMinOn_regTVULoGObj A h hμ
  obtain ⟨vBar, hvBar, hval, hgreat⟩ := strong_duality_discreteTube_psiNormSum A h hf_conv
    TauCeti.ite_ne_bot
    (fun u hu ↦ by simp only [f, hu, ↓reduceIte, ne_eq, EReal.coe_ne_top, not_false_eq_true])
    (fun u hu ↦ by simp only [f, hu, ↓reduceIte]) (fun u hu ↦ by
      simp only [f, hu, ↓reduceIte, psiNormSum_def, regTVULoGObj_def, tvUlogObj_def,
        ← EReal.coe_add]; rw [add_comm]) huMin hmin_u hf_conj
  have hmin_vBar : IsMinOn (smoothedDualObj A uLow uUpp μ) (unitBallFieldSet κ) vBar := by
    intro v hv; have hle := hgreat.2 ⟨v, hv, rfl⟩; dsimp only at hle
    change smoothedDualObj A uLow uUpp μ vBar ≤ smoothedDualObj A uLow uUpp μ v; linarith
  have hleast_dual : IsLeast (smoothedDualObj A uLow uUpp μ '' unitBallFieldSet κ)
      (smoothedDualObj A uLow uUpp μ vBar) :=
    ⟨⟨vBar, hvBar, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin_vBar hv⟩
  exact ⟨vBar, hvBar, hmin_vBar, (by linarith : -sInf (regTVULoGObj A μ '' discreteTube uLow uUpp) =
    smoothedDualObj A uLow uUpp μ vBar).trans hleast_dual.csInf_eq.symm⟩

/-- Primal recovery from a smoothed dual minimizer: from any constrained minimizer
`vBar ∈ unitBallFieldSet κ` of `smoothedDualObj A uLow uUpp μ`, the point
`uBar := tubeProj uLow uUpp (-(μ⁻¹ • A† vBar))` lies in `discreteTube uLow uUpp`, satisfies
`regTVULoGObj A μ uBar = -smoothedDualObj A uLow uUpp μ vBar`, and is the unique minimizer of
`regTVULoGObj A μ` on `discreteTube uLow uUpp`. -/
theorem primal_recovery_of_isMinOn_smoothedDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    {μ : ℝ} (hμ : 0 < μ) {vBar : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))}
    (hvBar : vBar ∈ unitBallFieldSet κ)
    (hmin : IsMinOn (smoothedDualObj A uLow uUpp μ) (unitBallFieldSet κ) vBar) :
    let uBar := tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A vBar))
    uBar ∈ discreteTube uLow uUpp ∧
      IsMinOn (regTVULoGObj A μ) (discreteTube uLow uUpp) uBar ∧
      regTVULoGObj A μ uBar = -smoothedDualObj A uLow uUpp μ vBar ∧
      ∀ u ∈ discreteTube uLow uUpp,
        IsMinOn (regTVULoGObj A μ) (discreteTube uLow uUpp) u → u = uBar := by
  dsimp only; set uBar := tubeProj uLow uUpp (-(μ⁻¹ • ContinuousLinearMap.adjoint A vBar))
  have huBar_mem : uBar ∈ discreteTube uLow uUpp := tubeProj_mem h _
  have hvi := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_unitBallFieldSet κ)
    (convexOn_smoothedDualObj A h hμ) hvBar (hasFDerivAt_smoothedDualObj A h hμ vBar)).mp hmin
  let w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
    WithLp.toLp 2 fun p ↦ if (A uBar) p = 0 then 0 else ‖(A uBar) p‖⁻¹ • (A uBar) p
  have hw_mem : w ∈ unitBallFieldSet κ := fun p ↦ by
    by_cases hp : (A uBar) p = 0
    · simp [w, hp]
    · simp only [w, hp, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), le_rfl]
  have hw_inner : ⟪A uBar, w⟫ = tvUlogObj A uBar := by
    rw [PiLp.inner_apply, tvUlogObj_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (A uBar) p = 0
    · simp [w, hp]
    · dsimp only [w]; rw [ite_eq_right hp, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hp]
  have hinner_ge : tvUlogObj A uBar ≤ ⟪A uBar, vBar⟫ := by
    have hvi_w := hvi w hw_mem; rw [smoothedDualGrad_def] at hvi_w
    change 0 ≤ ⟪-A uBar, w - vBar⟫ at hvi_w
    rw [inner_neg_left, inner_sub_right, neg_sub, sub_nonneg] at hvi_w; linarith [hw_inner]
  have hinner_eq : ⟪uBar, ContinuousLinearMap.adjoint A vBar⟫ = tvUlogObj A uBar := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact le_antisymm
      (by
        rw [tvUlogObj_def, real_inner_comm]
        exact inner_le_sum_norm_of_mem_unitBallFieldSet hvBar)
      hinner_ge
  have hsmooth_val : smoothedDualObj A uLow uUpp μ vBar =
      ⟪-ContinuousLinearMap.adjoint A vBar, uBar⟫ - (μ / 2) * ‖uBar‖ ^ 2 := by
    rw [smoothedDualObj_def]; set q := -(μ⁻¹ • ContinuousLinearMap.adjoint A vBar)
    have hq_norm : ‖μ⁻¹ • ContinuousLinearMap.adjoint A vBar‖ ^ 2 = ‖q‖ ^ 2 := by simp [q]
    have hq_inner : ⟪q, uBar⟫ = -μ⁻¹ * ⟪ContinuousLinearMap.adjoint A vBar, uBar⟫ := by
      simp [q, inner_neg_left, real_inner_smul_left]
    rw [hq_norm, norm_sub_sq_real q uBar, hq_inner, inner_neg_left]; field_simp [hμ.ne']; ring
  have hgap_zero : regTVULoGObj A μ uBar = -smoothedDualObj A uLow uUpp μ vBar := by
    rw [regTVULoGObj_def, hsmooth_val, inner_neg_left, real_inner_comm]; linarith [hinner_eq]
  have hmin_uBar : IsMinOn (regTVULoGObj A μ) (discreteTube uLow uUpp) uBar := fun u hu ↦ by
    have hgreat := isGreatest_nesterovSmoothObj_of_isConvexProj
      (-ContinuousLinearMap.adjoint A) (isConvexProj_discreteTube h) hμ vBar
    rw [nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A h hμ vBar] at hgreat
    have hle_smooth := hgreat.2 ⟨u, hu, rfl⟩; dsimp only at hle_smooth
    rw [neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at hle_smooth
    have hcs : ⟪vBar, A u⟫ ≤ tvUlogObj A u := by
      rw [tvUlogObj_def]; exact inner_le_sum_norm_of_mem_unitBallFieldSet hvBar
    change regTVULoGObj A μ uBar ≤ regTVULoGObj A μ u; rw [hgap_zero, regTVULoGObj_def]; linarith
  exact ⟨huBar_mem, hmin_uBar, hgap_zero, fun u hu hmin_u ↦
    eq_of_strongConvexOn_univ_discreteTube hμ (strongConvexOn_regTVULoGObj A μ)
      hu huBar_mem hmin_u hmin_uBar⟩

end

/-- Unscaled smoothed-dual expression omitting the prefactor `μ / 2` and evaluating
`(I - P_{[uLow, uUpp]})` at `+μ⁻¹ • A† v` rather than `-μ⁻¹ • A† v`. -/
noncomputable def preprintSmoothedDualObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (uLow uUpp : ι → ℝ) (μ : ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ‖μ⁻¹ • ContinuousLinearMap.adjoint A v‖ ^ 2 -
    ‖μ⁻¹ • ContinuousLinearMap.adjoint A v -
      tubeProj uLow uUpp (μ⁻¹ • ContinuousLinearMap.adjoint A v)‖ ^ 2

/-- Counterexample on a `1 × 1 × 1` grid with `A(z) = (z₀, 0, 0)`, box `[1, 2]`, `μ = 1`, and
`v = (1, 0, 0)`: the Nesterov smoothing `nesterovSmoothObj (-A†) (discreteTube uLow uUpp) 1 v`
equals `-3 / 2`, whereas `preprintSmoothedDualObj` evaluates to `1` (and even with `μ / 2`
restored, the missing minus sign inside `(I - P)` gives `1 / 2 ≠ -3 / 2`). -/
theorem erratum_smoothedDual_preprint_ne :
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun z ↦ WithLp.toLp 2 fun _ ↦ !₂[z 0, 0, 0]
        map_add' := fun x y ↦ by ext i c; fin_cases c <;> simp
        map_smul' := fun r x ↦ by ext i c; fin_cases c <;> simp
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ by
            fin_cases c <;> dsimp <;> fun_prop)) }
    let uLow : Fin 1 → ℝ := fun _ ↦ 1
    let uUpp : Fin 1 → ℝ := fun _ ↦ 2
    let v : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 fun _ ↦ !₂[1, 0, 0]
    nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) 1 v = -3 / 2 ∧
      preprintSmoothedDualObj A uLow uUpp 1 v = 1 ∧
      (1 / 2 : ℝ) * preprintSmoothedDualObj A uLow uUpp 1 v = 1 / 2 ∧
      preprintSmoothedDualObj A uLow uUpp 1 v ≠
        nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) 1 v ∧
      (1 / 2 : ℝ) * preprintSmoothedDualObj A uLow uUpp 1 v ≠
        nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) 1 v := by
  dsimp only
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun _ ↦ !₂[z 0, 0, 0]
      map_add' := fun x y ↦ by ext i c; fin_cases c <;> simp
      map_smul' := fun r x ↦ by ext i c; fin_cases c <;> simp
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ by
          fin_cases c <;> dsimp <;> fun_prop)) }
  let uLow : Fin 1 → ℝ := fun _ ↦ 1
  let uUpp : Fin 1 → ℝ := fun _ ↦ 2
  let v : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) :=
    WithLp.toLp 2 fun _ ↦ !₂[1, 0, 0]
  have hadj : ContinuousLinearMap.adjoint A v = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h1 := ContinuousLinearMap.adjoint_inner_right A (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) v
    simp only [PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_three, A, v] at h1
    norm_num at h1
    simpa using h1
  have hnorm_adj : ‖ContinuousLinearMap.adjoint A v‖ ^ 2 = 1 := by
    rw [hadj, PiLp.norm_sq_eq_of_L2]
    norm_num
  have htrue : nesterovSmoothObj (-ContinuousLinearMap.adjoint A) (discreteTube uLow uUpp) 1 v =
      -3 / 2 := by
    rw [nesterovSmoothObj_neg_adjoint_eq_smoothedDualObj A (fun _ ↦ by norm_num) one_pos v,
      smoothedDualObj_def, inv_one, one_smul, hnorm_adj]
    have hnorm_sub : ‖-ContinuousLinearMap.adjoint A v -
        tubeProj uLow uUpp (-ContinuousLinearMap.adjoint A v)‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [hadj, tubeProj_apply, uLow, uUpp]
      norm_num
    rw [hnorm_sub]
    norm_num
  have hpre : preprintSmoothedDualObj A uLow uUpp 1 v = 1 := by
    rw [preprintSmoothedDualObj, inv_one, one_smul, hnorm_adj]
    have hnorm_sub : ‖ContinuousLinearMap.adjoint A v -
        tubeProj uLow uUpp (ContinuousLinearMap.adjoint A v)‖ ^ 2 = 0 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [hadj, tubeProj_apply, uLow, uUpp]
    rw [hnorm_sub]
    norm_num
  refine ⟨htrue, hpre, by rw [hpre]; norm_num, ?_, ?_⟩ <;> linarith

/-- Counterexample for the `1 / (2 * μ)` quadratic regularization weight: for `μ = 2`, `A = 0`,
and `[uLow, uUpp] = [1, 2]` on `Fin 1`, the negated infimum of
`tvUlogObj 0 u + (1 / (2 * μ)) * ‖u‖ ^ 2` equals `-1 / 4`, whereas `sInf (smoothedDualObj 0 ... ''
S)` equals `-1` (matching `regTVULoGObj` with `(μ / 2) * ‖u‖ ^ 2`). -/
theorem erratum_regTVULoG_inv_param_ne :
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) := 0;
    let uLow : Fin 1 → ℝ := fun _ ↦ 1;
    let uUpp : Fin 1 → ℝ := fun _ ↦ 2;
    -sInf ((fun u ↦ tvUlogObj A u + (1 / (2 * (2 : ℝ))) * ‖u‖ ^ 2) ''
        discreteTube uLow uUpp) = -1 / 4 ∧
      sInf (smoothedDualObj A uLow uUpp 2 '' unitBallFieldSet (Fin 1)) = -1 ∧
      -sInf ((fun u ↦ tvUlogObj A u + (1 / (2 * (2 : ℝ))) * ‖u‖ ^ 2) ''
          discreteTube uLow uUpp) ≠
        sInf (smoothedDualObj A uLow uUpp 2 '' unitBallFieldSet (Fin 1)) := by
  dsimp only
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) := 0
  let uLow : Fin 1 → ℝ := fun _ ↦ 1
  let uUpp : Fin 1 → ℝ := fun _ ↦ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have hu₀ : u₀ ∈ discreteTube uLow uUpp := fun _ ↦ by simp [u₀, uLow, uUpp]
  have hu₀_norm : ‖u₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    norm_num [u₀]
  have htv0 : ∀ u, tvUlogObj A u = 0 := fun u ↦ by simp [tvUlogObj_def, A]
  have hleast1 : IsLeast ((fun u ↦ tvUlogObj A u + (1 / (2 * (2 : ℝ))) * ‖u‖ ^ 2) ''
      discreteTube uLow uUpp) (1 / 4 : ℝ) := by
    refine ⟨⟨u₀, hu₀, by dsimp only; rw [htv0, hu₀_norm]; norm_num⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [htv0, zero_add, PiLp.norm_sq_eq_of_L2]
    have h1 : 1 ≤ ‖u 0‖ ^ 2 := by
      have hu0 := (hu 0).1
      simp only [uLow, Real.norm_eq_abs] at hu0 ⊢
      nlinarith [abs_nonneg (u 0), le_abs_self (u 0)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    linarith
  have hleast2 : IsLeast ((regTVULoGObj A 2) '' discreteTube uLow uUpp) 1 := by
    refine ⟨⟨u₀, hu₀, by rw [regTVULoGObj_def, htv0, hu₀_norm]; norm_num⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [regTVULoGObj_def, htv0, zero_add, PiLp.norm_sq_eq_of_L2]
    have h1 : 1 ≤ ‖u 0‖ ^ 2 := by
      have hu0 := (hu 0).1
      simp only [uLow, Real.norm_eq_abs] at hu0 ⊢
      nlinarith [abs_nonneg (u 0), le_abs_self (u 0)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    linarith
  obtain ⟨_, _, _, hdual_eq⟩ := strong_duality_regTVULoG_smoothedDual A (uLow := uLow)
    (uUpp := uUpp) (fun _ ↦ by norm_num) (by norm_num : (0 : ℝ) < 2)
  have h1 : sInf ((fun u ↦ tvUlogObj A u + (1 / (2 * (2 : ℝ))) * ‖u‖ ^ 2) ''
      discreteTube uLow uUpp) = 1 / 4 := hleast1.csInf_eq
  have h2 : sInf (smoothedDualObj A uLow uUpp 2 '' unitBallFieldSet (Fin 1)) = -1 := by
    rw [← hdual_eq, hleast2.csInf_eq]
  refine ⟨by rw [h1]; norm_num, h2, by rw [h1, h2]; norm_num⟩

/-- Two-dimensional discrete isotropic gradient operator on `EuclideanSpace ℝ (Fin N₁ × Fin N₂)`
with homogeneous Neumann boundary clamping (`clampSucc`). -/
noncomputable def discreteGrad2D (N₁ N₂ : ℕ) : EuclideanSpace ℝ (Fin N₁ × Fin N₂) →L[ℝ]
    PiLp 2 (fun _ : Fin N₁ × Fin N₂ ↦ EuclideanSpace ℝ (Fin 2)) where
  toFun f := WithLp.toLp 2 fun p : Fin N₁ × Fin N₂ ↦
    !₂[f (clampSucc p.1, p.2) - f p, f (p.1, clampSucc p.2) - f p]
  map_add' f g := by ext p c; fin_cases c <;> simp <;> ring
  map_smul' c f := by ext p a; fin_cases a <;> simp <;> ring
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
    fin_cases c <;> dsimp <;> fun_prop

@[simp, grind =]
theorem discreteGrad2D_apply (N₁ N₂ : ℕ) (f : EuclideanSpace ℝ (Fin N₁ × Fin N₂))
    (p : Fin N₁ × Fin N₂) :
    discreteGrad2D N₁ N₂ f p = !₂[f (clampSucc p.1, p.2) - f p, f (p.1, clampSucc p.2) - f p] :=
  rfl

/-- Constrained total-variation (CTV) denoising objective `‖f - fDelta‖ ^ 2 + lam * ∑ p, ‖(D f) p‖`.
-/
noncomputable def ctvDenoisingObj {ι κ : Type*} [Fintype ι] [Fintype κ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ F))
    (fDelta : EuclideanSpace ℝ ι) (lam : ℝ) (f : EuclideanSpace ℝ ι) : ℝ :=
  ‖f - fDelta‖ ^ 2 + lam * ∑ p : κ, ‖(D f) p‖

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».ctvDenoisingObj`. -/
theorem ctvDenoisingObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ F))
    (fDelta : EuclideanSpace ℝ ι) (lam : ℝ) (f : EuclideanSpace ℝ ι) :
    ctvDenoisingObj D fDelta lam f = ‖f - fDelta‖ ^ 2 + lam * ∑ p : κ, ‖(D f) p‖ := rfl

/-- Scaling equivalence `regTVULoGObj A μ u = (μ / 2) * ctvDenoisingObj A 0 (2 / μ) u` (`0 < μ`).
-/
theorem regTVULoGObj_eq_smul_ctvDenoisingObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {μ : ℝ} (hμ : 0 < μ) (u : EuclideanSpace ℝ ι) :
    regTVULoGObj A μ u = (μ / 2) * ctvDenoisingObj A 0 (2 / μ) u := by
  rw [regTVULoGObj_def, ctvDenoisingObj_def, tvUlogObj_def, sub_zero]; field_simp [hμ.ne']; ring

/-- `ctvDenoisingObj D fDelta lam` is `2`-strongly convex on `Set.univ` whenever `0 ≤ lam`. -/
theorem strongConvexOn_ctvDenoisingObj {ι κ : Type*} [Fintype ι] [Fintype κ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ F))
    (fDelta : EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ 2 (ctvDenoisingObj D fDelta lam) := by
  rw [strongConvexOn_iff_convex]
  have hquad : ConvexOn ℝ Set.univ
      (fun f : EuclideanSpace ℝ ι ↦ ‖f - fDelta‖ ^ 2 - (2 : ℝ) / 2 * ‖f‖ ^ 2) := by
    rw [show (fun f : EuclideanSpace ℝ ι ↦ ‖f - fDelta‖ ^ 2 - (2 : ℝ) / 2 * ‖f‖ ^ 2) =
        fun f ↦ -2 * ⟪f, fDelta⟫ + ‖fDelta‖ ^ 2 from by ext f; rw [norm_sub_sq_real]; ring]
    refine ⟨convex_univ, fun f₁ _ f₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    have hconst : ‖fDelta‖ ^ 2 = a * ‖fDelta‖ ^ 2 + b * ‖fDelta‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  rw [show (fun f : EuclideanSpace ℝ ι ↦ ctvDenoisingObj D fDelta lam f - (2 : ℝ) / 2 * ‖f‖ ^ 2) =
      fun f ↦ (‖f - fDelta‖ ^ 2 - (2 : ℝ) / 2 * ‖f‖ ^ 2) + lam * ∑ p : κ, ‖(D f) p‖ from by
    ext f; rw [ctvDenoisingObj_def]; ring]
  exact hquad.add ((convexOn_sum_norm_comp D).smul hlam)

/-- Existence and uniqueness of a minimizer of `ctvDenoisingObj D fDelta lam` on
`discreteTube fLow fUpp` whenever `∀ i, fLow i ≤ fUpp i` and `0 ≤ lam`. -/
theorem existsUnique_isMinOn_ctvDenoisingObj {ι κ : Type*} [Fintype ι] [Fintype κ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ F))
    (fDelta : EuclideanSpace ℝ ι) {fLow fUpp : ι → ℝ} (h : ∀ i, fLow i ≤ fUpp i)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! fBar, fBar ∈ discreteTube fLow fUpp ∧
      IsMinOn (ctvDenoisingObj D fDelta lam) (discreteTube fLow fUpp) fBar := by
  have hcont : Continuous (ctvDenoisingObj D fDelta lam) := by
    rw [show ctvDenoisingObj D fDelta lam =
        fun f ↦ ‖f - fDelta‖ ^ 2 + lam * ∑ p : κ, ‖(D f) p‖ from
      funext (ctvDenoisingObj_def D fDelta lam)]; fun_prop
  obtain ⟨fBar, hfBar, hmin⟩ := (isCompact_discreteTube fLow fUpp).exists_isMinOn
    (nonempty_discreteTube_iff.mpr h) hcont.continuousOn
  exact ⟨fBar, ⟨hfBar, hmin⟩, fun f' ⟨hf', hmin'⟩ ↦
    eq_of_strongConvexOn_univ_discreteTube zero_lt_two
      (strongConvexOn_ctvDenoisingObj D fDelta hlam) hf' hfBar hmin' hmin⟩

/-- Existence and uniqueness of a minimizer for 2D CTV denoising on `discreteTube fLow fUpp`
whenever `∀ p, fLow p ≤ fUpp p` and `0 < lam`. -/
theorem existsUnique_isMinOn_ctvDenoising2D (N₁ N₂ : ℕ)
    (fDelta : EuclideanSpace ℝ (Fin N₁ × Fin N₂)) {fLow fUpp : Fin N₁ × Fin N₂ → ℝ}
    (h : ∀ p, fLow p ≤ fUpp p) {lam : ℝ} (hlam : 0 < lam) :
    ∃! fBar, fBar ∈ discreteTube fLow fUpp ∧
      IsMinOn (ctvDenoisingObj (discreteGrad2D N₁ N₂) fDelta lam) (discreteTube fLow fUpp) fBar :=
  existsUnique_isMinOn_ctvDenoisingObj (discreteGrad2D N₁ N₂) fDelta h hlam.le

end SmoothedDualAndRegularizedPrimal

/-! ### 2. Algorithm 1 (`alg:fgp`): Fast Gradient Projection (FGP) Convergence -/

section FGPConvergence

/-- For any closed convex set `C` with convex projection `P` and step size `0 < γ`, the proximal
operator of `erealIndicator C` coincides with `P`. -/
theorem proximalMap_erealIndicator_eq_of_isConvexProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {P : H → H} (hP : TauCeti.IsConvexProj C P)
    {γ : ℝ≥0} (hγ : 0 < γ) (v : H) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) γ v = P v := by
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator C) :=
    TauCeti.isProper_erealIndicator_iff.mpr ⟨P 0, hP.mem 0⟩
  have hconv : Convex ℝ {p : H × ℝ | TauCeti.erealIndicator C p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator C) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hC_closed
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hγ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.erealIndicator_ne_bot C _, ?_, fun y ↦ ?_⟩
  · rw [TauCeti.erealIndicator_of_mem (hP.mem v)]; exact EReal.zero_ne_top
  · rw [TauCeti.erealIndicator_of_mem (hP.mem v), zero_add, innerₗ_apply_apply]
    by_cases hy : y ∈ C
    · rw [TauCeti.erealIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        real_inner_smul_right, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg γ))
        (hP.inner_nonpos v hy)
    · rw [TauCeti.erealIndicator_of_notMem hy]; exact le_top

/-- Proximal operator of `erealIndicator (unitBallFieldSet κ)` equals `projUnitBallField` for
`0 < γ`. -/
theorem proximalMap_erealIndicator_unitBallFieldSet (κ : Type*) [Fintype κ]
    {γ : ℝ≥0} (hγ : 0 < γ) (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    TauCeti.proximalMap (TauCeti.erealIndicator (unitBallFieldSet κ)) γ v = projUnitBallField v :=
  proximalMap_erealIndicator_eq_of_isConvexProj (isClosed_unitBallFieldSet κ)
    (convex_unitBallFieldSet κ) (isConvexProj_unitBallFieldSet κ) hγ v

/-- Proximal-gradient step for `erealIndicator (unitBallFieldSet κ)` reduces to
`TauCeti.projGradStep projUnitBallField g (γ : ℝ) v`. -/
theorem proxGradStep_erealIndicator_unitBallFieldSet {κ : Type*} [Fintype κ]
    (g : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) →
      PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {γ : ℝ≥0} (hγ : 0 < γ) (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    TauCeti.proxGradStep g (TauCeti.erealIndicator (unitBallFieldSet κ)) γ v =
      TauCeti.projGradStep projUnitBallField g (γ : ℝ) v := by
  rw [TauCeti.proxGradStep_def, TauCeti.projGradStep_apply,
    proximalMap_erealIndicator_unitBallFieldSet κ hγ]

section NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Primal iterate sequence `u_k` of the fast gradient projection (FGP) method with gradient map
`gradPhi`, constraint set `C`, step length `β`, and initial guess `u₀`. -/
noncomputable def fgpX (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) : ℕ → H :=
  TauCeti.fistaX gradPhi (TauCeti.erealIndicator C) β TauCeti.nesterovWeight u₀

/-- Extrapolated momentum sequence `v_k` of the fast gradient projection (FGP) method with
gradient map `gradPhi`, constraint set `C`, step length `β`, and initial guess `u₀`. -/
noncomputable def fgpY (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) : ℕ → H :=
  TauCeti.fistaY gradPhi (TauCeti.erealIndicator C) β TauCeti.nesterovWeight u₀

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».fgpX`. -/
theorem fgpX_def (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) :
    fgpX gradPhi C β u₀ =
      TauCeti.fistaX gradPhi (TauCeti.erealIndicator C) β TauCeti.nesterovWeight u₀ := rfl

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».fgpY`. -/
theorem fgpY_def (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) :
    fgpY gradPhi C β u₀ =
      TauCeti.fistaY gradPhi (TauCeti.erealIndicator C) β TauCeti.nesterovWeight u₀ := rfl

@[simp, grind =]
theorem fgpX_zero (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) :
    fgpX gradPhi C β u₀ 0 = u₀ := TauCeti.fistaX_zero _ _ _ _ _

@[simp, grind =]
theorem fgpY_zero (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) :
    fgpY gradPhi C β u₀ 0 = u₀ := TauCeti.fistaY_zero _ _ _ _ _

/-- Momentum extrapolation update of the fast gradient projection method:
`v_{k+1} = u_{k+1} + ((t_k - 1) / t_{k+1}) • (u_{k+1} - u_k)`. -/
theorem fgpY_succ (gradPhi : H → H) (C : Set H) (β : ℝ≥0) (u₀ : H) (k : ℕ) :
    fgpY gradPhi C β u₀ (k + 1) = fgpX gradPhi C β u₀ (k + 1) +
      ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
        (fgpX gradPhi C β u₀ (k + 1) - fgpX gradPhi C β u₀ k) :=
  TauCeti.fistaY_succ _ _ _ _ _ k

end NormedSpace

section HilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected gradient update of the fast gradient projection method onto a closed convex set `C`
with convex metric projection `P` and step length `0 < β`. -/
theorem fgpX_succ (gradPhi : H → H) {C : Set H} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {P : H → H} (hP : TauCeti.IsConvexProj C P) {β : ℝ≥0} (hβ : 0 < β) (u₀ : H) (k : ℕ) :
    fgpX gradPhi C β u₀ (k + 1) =
      P (fgpY gradPhi C β u₀ k - (β : ℝ) • gradPhi (fgpY gradPhi C β u₀ k)) := by
  rw [fgpX_def, fgpY_def, TauCeti.fistaX_succ, TauCeti.proxGradStep_def,
    proximalMap_erealIndicator_eq_of_isConvexProj hC_closed hC_conv hP hβ]

/-- Fast gradient projection $O(1 / k^2)$ convergence rate on any real Hilbert space for a convex
`L`-smooth objective `φ` over a closed convex set `C` with step length `0 < β` satisfying
`(β : ℝ) * L ≤ 1`. -/
theorem fgp_sub_le {φ : H → ℝ} {gradPhi : H → H} {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {P : H → H} (hP : TauCeti.IsConvexProj C P)
    (hφ_conv : ConvexOn ℝ Set.univ φ) {L : ℝ} (hLip : TauCeti.HasLipschitzGrad L φ gradPhi)
    {β : ℝ≥0} (hβ : 0 < β) (hβL : (β : ℝ) * L ≤ 1) (u₀ : H) {uStar : H} (huStar : uStar ∈ C)
    {k : ℕ} (hk : 1 ≤ k) :
    fgpX gradPhi C β u₀ k ∈ C ∧
      φ (fgpX gradPhi C β u₀ k) - φ uStar ≤
        2 * ‖u₀ - uStar‖ ^ 2 / ((β : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le' hk
  have hk_mem : fgpX gradPhi C β u₀ k ∈ C := by
    rw [hkm, fgpX_succ gradPhi hC_closed hC_conv hP hβ u₀ m]; exact hP.mem _
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (TauCeti.isProper_erealIndicator_iff.mpr ⟨uStar, huStar⟩)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hC_closed)
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr hC_conv) hβ
    (fun w y ↦ hLip.apply_le_add_inner_add_div_norm_sq y w)
    (fun y z ↦ hφ_conv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt y) z) hβL
    (TauCeti.isAcceleratedProxGradSeq_fista _ _ β TauCeti.isNesterovWeightSeq_nesterovWeight u₀)
    (z := uStar) (by rw [TauCeti.erealIndicator_of_mem huStar]; exact EReal.zero_ne_top) hk
  rw [← fgpX_def, fgpX_zero] at hrate
  have hc : ∀ {u : H}, u ∈ C →
      TauCeti.compositeObj φ (TauCeti.erealIndicator C) u = φ u := fun hu ↦ by
    rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hu, EReal.toReal_zero, add_zero]
  rw [hc hk_mem, hc huStar] at hrate; exact ⟨hk_mem, hrate⟩

end HilbertSpace

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Primal iterate sequence `u_k` of fast gradient projection (FGP) applied to
`smoothedDualObj A uLow uUpp μ` over `unitBallFieldSet κ`, via `TauCeti.fistaX`. -/
noncomputable def fgpDualX (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    ℕ → PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.fistaX (smoothedDualGrad A uLow uUpp μ) (TauCeti.erealIndicator (unitBallFieldSet κ))
    γ TauCeti.nesterovWeight v₀

/-- Extrapolated momentum sequence `v_k` of fast gradient projection (FGP) on the smoothed dual,
via `TauCeti.fistaY`. -/
noncomputable def fgpDualY (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    ℕ → PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.fistaY (smoothedDualGrad A uLow uUpp μ) (TauCeti.erealIndicator (unitBallFieldSet κ))
    γ TauCeti.nesterovWeight v₀

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».fgpDualX`. -/
theorem fgpDualX_def (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualX A uLow uUpp μ γ v₀ = TauCeti.fistaX (smoothedDualGrad A uLow uUpp μ)
      (TauCeti.erealIndicator (unitBallFieldSet κ)) γ TauCeti.nesterovWeight v₀ := rfl

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».fgpDualY`. -/
theorem fgpDualY_def (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualY A uLow uUpp μ γ v₀ = TauCeti.fistaY (smoothedDualGrad A uLow uUpp μ)
      (TauCeti.erealIndicator (unitBallFieldSet κ)) γ TauCeti.nesterovWeight v₀ := rfl

/-- Identification of `fgpDualX` with general `fgpX` on `unitBallFieldSet κ`. -/
theorem fgpDualX_eq_fgpX (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualX A uLow uUpp μ γ v₀ =
      fgpX (smoothedDualGrad A uLow uUpp μ) (unitBallFieldSet κ) γ v₀ := rfl

/-- Identification of `fgpDualY` with general `fgpY` on `unitBallFieldSet κ`. -/
theorem fgpDualY_eq_fgpY (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualY A uLow uUpp μ γ v₀ =
      fgpY (smoothedDualGrad A uLow uUpp μ) (unitBallFieldSet κ) γ v₀ := rfl

@[simp, grind =]
theorem fgpDualX_zero (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualX A uLow uUpp μ γ v₀ 0 = v₀ := TauCeti.fistaX_zero _ _ _ _ _

@[simp, grind =]
theorem fgpDualY_zero (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    fgpDualY A uLow uUpp μ γ v₀ 0 = v₀ := TauCeti.fistaY_zero _ _ _ _ _

/-- Projected gradient update of fast gradient projection on the smoothed dual:
`u_{k+1} = projUnitBallField (v_k - γ • smoothedDualGrad A uLow uUpp μ v_k)` for `0 < γ`. -/
theorem fgpDualX_succ (uLow uUpp : ι → ℝ) (μ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    fgpDualX A uLow uUpp μ γ v₀ (k + 1) =
      projUnitBallField (fgpDualY A uLow uUpp μ γ v₀ k -
        (γ : ℝ) • smoothedDualGrad A uLow uUpp μ (fgpDualY A uLow uUpp μ γ v₀ k)) := by
  rw [fgpDualX_eq_fgpX, fgpDualY_eq_fgpY]
  exact fgpX_succ _ (isClosed_unitBallFieldSet κ) (convex_unitBallFieldSet κ)
    (isConvexProj_unitBallFieldSet κ) hγ v₀ k

/-- Momentum extrapolation update of fast gradient projection on the smoothed dual:
`v_{k+1} = u_{k+1} + ((t_k - 1) / t_{k+1}) • (u_{k+1} - u_k)`. -/
theorem fgpDualY_succ (uLow uUpp : ι → ℝ) (μ : ℝ) (γ : ℝ≥0)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    fgpDualY A uLow uUpp μ γ v₀ (k + 1) = fgpDualX A uLow uUpp μ γ v₀ (k + 1) +
      ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
        (fgpDualX A uLow uUpp μ γ v₀ (k + 1) - fgpDualX A uLow uUpp μ γ v₀ k) :=
  TauCeti.fistaY_succ _ _ _ _ _ k

/-- For `0 < γ` and `1 ≤ k`, every FGP iterate `fgpDualX A uLow uUpp μ γ v₀ k` lies in
`unitBallFieldSet κ`. -/
theorem fgpDualX_mem_unitBallFieldSet (uLow uUpp : ι → ℝ) (μ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) {k : ℕ} (hk : 1 ≤ k) :
    fgpDualX A uLow uUpp μ γ v₀ k ∈ unitBallFieldSet κ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [fgpDualX_succ A uLow uUpp μ hγ v₀ m]; exact projUnitBallField_mem _

/-- Fast gradient projection $O(1 / k^2)$ convergence rate for `smoothedDualObj` with any step
size `γ > 0` satisfying `(γ : ℝ) * (‖A‖ ^ 2 / μ) ≤ 1`. -/
theorem smoothedDualObj_fgpDualX_sub_le {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ}
    (hμ : 0 < μ) {γ : ℝ≥0} (hγ : 0 < γ) (hγL : (γ : ℝ) * (‖A‖ ^ 2 / μ) ≤ 1)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {vBar : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} (hvBar : vBar ∈ unitBallFieldSet κ)
    {k : ℕ} (hk : 1 ≤ k) :
    fgpDualX A uLow uUpp μ γ v₀ k ∈ unitBallFieldSet κ ∧
      smoothedDualObj A uLow uUpp μ (fgpDualX A uLow uUpp μ γ v₀ k) -
          smoothedDualObj A uLow uUpp μ vBar ≤
        2 * ‖v₀ - vBar‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  rw [fgpDualX_eq_fgpX]
  exact fgp_sub_le (isClosed_unitBallFieldSet κ) (convex_unitBallFieldSet κ)
    (isConvexProj_unitBallFieldSet κ) (convexOn_smoothedDualObj A h hμ)
    (hasLipschitzGrad_smoothedDualObj A h hμ) hγ hγL v₀ hvBar hk

private lemma smoothedDualObj_fgpDualX_sub_le_inv {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hAL : ‖A‖ ^ 2 / μ ≤ L)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {vBar : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} (hvBar : vBar ∈ unitBallFieldSet κ)
    {k : ℕ} (hk : 1 ≤ k) :
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
    fgpDualX A uLow uUpp μ γ v₀ k ∈ unitBallFieldSet κ ∧
      smoothedDualObj A uLow uUpp μ (fgpDualX A uLow uUpp μ γ v₀ k) -
          smoothedDualObj A uLow uUpp μ vBar ≤
        2 * L * ‖v₀ - vBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  dsimp only; let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (inv_pos.mpr hL)
  have hγL : (γ : ℝ) * (‖A‖ ^ 2 / μ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hAL (inv_nonneg.mpr hL.le)).trans_eq (inv_mul_cancel₀ hL.ne')
  obtain ⟨hk_mem, hrate⟩ := smoothedDualObj_fgpDualX_sub_le A h hμ hγ hγL v₀ hvBar hk
  refine ⟨hk_mem, hrate.trans_eq ?_⟩
  change 2 * ‖v₀ - vBar‖ ^ 2 / (L⁻¹ * ((k : ℝ) + 1) ^ 2) =
    2 * L * ‖v₀ - vBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2
  field_simp [hL.ne']

/-- Fast gradient projection $O(1 / k^2)$ convergence rate for a nonzero operator `A ≠ 0` with
exact inverse-Lipschitz step size `γ = (‖A‖ ^ 2 / μ)⁻¹`. -/
theorem smoothedDualObj_fgpDualX_sub_le_exact (hA : A ≠ 0) {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) {μ : ℝ} (hμ : 0 < μ)
    (v₀ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {vBar : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} (hvBar : vBar ∈ unitBallFieldSet κ)
    {k : ℕ} (hk : 1 ≤ k) :
    let γ : ℝ≥0 := ⟨(‖A‖ ^ 2 / μ)⁻¹, inv_nonneg.mpr (div_nonneg (sq_nonneg ‖A‖) hμ.le)⟩
    fgpDualX A uLow uUpp μ γ v₀ k ∈ unitBallFieldSet κ ∧
      smoothedDualObj A uLow uUpp μ (fgpDualX A uLow uUpp μ γ v₀ k) -
          smoothedDualObj A uLow uUpp μ vBar ≤
        2 * (‖A‖ ^ 2 / μ) * ‖v₀ - vBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  smoothedDualObj_fgpDualX_sub_le_inv A h hμ (div_pos (pow_pos (norm_pos_iff.mpr hA) 2) hμ)
    le_rfl v₀ hvBar hk

end

/-- Specialization of fast gradient projection convergence to `tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂`
at a constrained minimizer `vBar ∈ unitBallFieldSet (DiscreteGrid N₁ N₂ K)`. -/
theorem smoothedDualObj_fgpDualX_sub_le_tvUlogOp (N₁ N₂ K : ℕ) (t : Fin K → ℝ)
    (w₁ w₂ b h₁ h₂ : ℝ) {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} (h : ∀ p, uLow p ≤ uUpp p)
    {μ : ℝ} (hμ : 0 < μ) (v₀ : GradFieldSpace N₁ N₂ K) :
    let A := tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂
    let L := max (‖A‖ ^ 2 / μ) 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (zero_lt_one.trans_le (le_max_right _ _)).le⟩
    ∃ vBar ∈ unitBallFieldSet (DiscreteGrid N₁ N₂ K),
      IsMinOn (smoothedDualObj A uLow uUpp μ) (unitBallFieldSet (DiscreteGrid N₁ N₂ K)) vBar ∧
      ∀ k : ℕ, 1 ≤ k →
        fgpDualX A uLow uUpp μ γ v₀ k ∈ unitBallFieldSet (DiscreteGrid N₁ N₂ K) ∧
        smoothedDualObj A uLow uUpp μ (fgpDualX A uLow uUpp μ γ v₀ k) -
            smoothedDualObj A uLow uUpp μ vBar ≤
          2 * L * ‖v₀ - vBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  dsimp only; set A := tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂; set L := max (‖A‖ ^ 2 / μ) 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨vBar, hvBar, hmin⟩ := exists_isMinOn_smoothedDualObj A h hμ
  exact ⟨vBar, hvBar, hmin, fun k hk ↦
    smoothedDualObj_fgpDualX_sub_le_inv A h hμ hL (le_max_left _ _) v₀ hvBar hk⟩

end FGPConvergence

end Papers.arxiv_2307_15489
