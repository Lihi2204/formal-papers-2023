module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerMultiplier
public import Papers.arxiv_2306_16597.ParameterizationUnfolding

/-!
# Banach-Space Fréchet Derivative $D\Psi$ and Fourier Representation

Formalization under standard Lean axioms of Section 2.5 of *Weighted Birkhoff Averages and the
Parameterization Method* (`invCirclesSubmission.tex`,
`arXiv:2306.16597v1`, `\label{sec:Newton}`, `\label{eq:homEq}`, `\label{rem:fastAlg}`), building
on `Papers.«arxiv-2306.16597».ParameterizationUnfolding`:

- **Banach-space Fréchet derivative $D\Psi$**: `circleRotMap`, `circleRotCompCLM`,
  `circleUnfoldedOp`, `circlePointwiseDerivCLM`, `circleUnfoldedDerivL1`, `circleUnfoldedDerivL2`,
  `circleUnfoldedDerivCLM`, and `hasFDerivAt_circleUnfoldedOp` on
  $\mathbb{R} \times C(\mathbb{T}, \mathbb{R}^2)$.
- **Wiener $\ell^1(\mathbb{Z})$ Fourier shift and phase-defect identities**:
  `fourierSynthesis_unit_shiftMultiplier_eq_circleRotation`, `fourierSynthesis_unit_eval_zero`, and
  `paramPhaseDefect_fourierSynthesis_re`.

## Main declarations

- `Papers.«arxiv-2306.16597».circleRotMap`, `Papers.«arxiv-2306.16597».circleRotCompCLM`,
  `Papers.«arxiv-2306.16597».circleUnfoldedOp`, `Papers.«arxiv-2306.16597».circlePointwiseDerivCLM`,
  `Papers.«arxiv-2306.16597».circleUnfoldedDerivL1`,
  `Papers.«arxiv-2306.16597».circleUnfoldedDerivL2`,
  `Papers.«arxiv-2306.16597».circleUnfoldedDerivCLM`,
  `Papers.«arxiv-2306.16597».hasFDerivAt_circleUnfoldedOp`.
- `Papers.«arxiv-2306.16597».fourierSynthesis_unit_shiftMultiplier_eq_circleRotation`,
  `Papers.«arxiv-2306.16597».fourierSynthesis_unit_eval_zero`,
  `Papers.«arxiv-2306.16597».paramPhaseDefect_fourierSynthesis_re`.

## Source correspondence

Corresponds to `invCirclesSubmission.tex`, Section 2.5
(`\label{sec:Newton}`, `\label{eq:homEq}`, `\label{rem:fastAlg}`, lines 1201–1376).
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

/-! ### Banach-space Fréchet derivative $D\Psi$ and $\ell^1(\mathbb{Z})$ Fourier representation -/

section BanachNewton

/-- Continuous circle rotation map `UnitAddCircle → UnitAddCircle`. -/
noncomputable def circleRotMap (ρ : ℝ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨circleRotation ρ, (isOrientationPreservingCircleHomeo_circleRotation ρ).1⟩

/-- Right composition by `circleRotation ρ` as a bounded linear operator on
$C(\mathbb{T}, \mathbb{R}^2)$. -/
noncomputable def circleRotCompCLM (ρ : ℝ) :
    C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) :=
  ContinuousMap.compCLM ℝ (EuclideanSpace ℝ (Fin 2)) (circleRotMap ρ)

/-- Unfolded parameterization operator $\Psi : \mathbb{R} \times C(\mathbb{T}, \mathbb{R}^2) \to
\mathbb{R} \times C(\mathbb{T}, \mathbb{R}^2)$ on the Banach space of continuous planar loops
for a continuous map $F$ (`hF : Continuous F`). -/
noncomputable def circleUnfoldedOp
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : Continuous F)
    (pBar η : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) :=
  (⟪pBar - p.2 0, η⟫_ℝ,
    ⟨fun θ ↦ F (p.2 θ) - (1 + p.1) • p.2 (circleRotation ρ θ),
      (hF.comp p.2.continuous).sub ((continuous_const (y := (1 + p.1))).smul
        (p.2.continuous.comp (isOrientationPreservingCircleHomeo_circleRotation ρ).1))⟩)

lemma circleUnfoldedOp_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : Continuous F)
    (pBar η : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    circleUnfoldedOp F hF pBar η ρ p =
      (⟪pBar - p.2 0, η⟫_ℝ,
        ⟨fun θ ↦ F (p.2 θ) - (1 + p.1) • p.2 (circleRotation ρ θ),
          (hF.comp p.2.continuous).sub ((continuous_const (y := (1 + p.1))).smul
            (p.2.continuous.comp (isOrientationPreservingCircleHomeo_circleRotation ρ).1))⟩) := rfl

@[simp, grind =]
lemma circleUnfoldedOp_fst
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : Continuous F)
    (pBar η : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    (circleUnfoldedOp F hF pBar η ρ p).1 = ⟪pBar - p.2 0, η⟫_ℝ := rfl

@[simp, grind =]
lemma circleUnfoldedOp_snd_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : Continuous F)
    (pBar η : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) (θ : UnitAddCircle) :
    (circleUnfoldedOp F hF pBar η ρ p).2 θ =
      F (p.2 θ) - (1 + p.1) • p.2 (circleRotation ρ θ) := rfl

/-- Pointwise multiplication by $\mathrm{d}F(K(\theta))$ as a bounded linear operator on
$C(\mathbb{T}, \mathbb{R}^2)$. -/
noncomputable def circlePointwiseDerivCLM
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) :=
  let DFmap : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun θ ↦ fderiv ℝ F (K θ), (hF.continuous_fderiv two_ne_zero).comp K.continuous⟩
  let T : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) :=
    { toFun Δ := ⟨fun θ ↦ fderiv ℝ F (K θ) (Δ θ), DFmap.continuous.clm_apply Δ.continuous⟩
      map_add' Δ₁ Δ₂ := by ext θ; simp
      map_smul' c Δ := by ext θ; simp }
  LinearMap.mkContinuous T ‖DFmap‖ fun Δ ↦
    (ContinuousMap.norm_le (T Δ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun θ ↦
      ((fderiv ℝ F (K θ)).le_opNorm (Δ θ)).trans
        (mul_le_mul (DFmap.norm_coe_le_norm θ) (Δ.norm_coe_le_norm θ) (norm_nonneg _)
          (norm_nonneg _))

/-- Explicit pointwise evaluation of `circlePointwiseDerivCLM`. -/
@[simp, grind =]
lemma circlePointwiseDerivCLM_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (K Δ : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) (θ : UnitAddCircle) :
    circlePointwiseDerivCLM F hF K Δ θ = fderiv ℝ F (K θ) (Δ θ) := rfl

/-- First component of the Fréchet derivative $D\Psi(\beta, K)$,
$(\delta, \Delta) \mapsto -\langle \Delta(0), \eta \rangle$. -/
noncomputable def circleUnfoldedDerivL1 (η : EuclideanSpace ℝ (Fin 2)) :
    (ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) →L[ℝ] ℝ :=
  -(innerSL ℝ η).comp ((ContinuousMap.evalCLM ℝ (0 : UnitAddCircle)).comp
    (ContinuousLinearMap.snd ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))))

/-- Second component of the Fréchet derivative $D\Psi(\beta, K)$,
$(\delta, \Delta) \mapsto (\theta \mapsto -\delta K(\theta + \rho)
+ \mathrm{d}F(K(\theta))\Delta(\theta) - (1 + \beta)\Delta(\theta + \rho))$. -/
noncomputable def circleUnfoldedDerivL2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (ρ β : ℝ) (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    (ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) :=
  (-(ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (circleRotCompCLM ρ K)).comp
    (ContinuousLinearMap.fst ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))) +
  (((circlePointwiseDerivCLM F hF K) - (1 + β) • circleRotCompCLM ρ).comp
    (ContinuousLinearMap.snd ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))))

/-- Pointwise evaluation of `circleUnfoldedDerivL2`. -/
@[simp, grind =]
lemma circleUnfoldedDerivL2_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (ρ β : ℝ) (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))
    (v : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) (θ : UnitAddCircle) :
    circleUnfoldedDerivL2 F hF ρ β K v θ =
      -v.1 • K (circleRotation ρ θ) + fderiv ℝ F (K θ) (v.2 θ) -
        (1 + β) • v.2 (circleRotation ρ θ) := by
  simp only [circleUnfoldedDerivL2, FunLike.coe_add, FunLike.coe_neg,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    Function.comp_apply, ContinuousMap.coe_add, ContinuousMap.coe_neg, ContinuousMap.coe_sub,
    ContinuousMap.coe_smul, circlePointwiseDerivCLM_apply]
  change -(v.1 • (circleRotCompCLM ρ K) θ) +
      (fderiv ℝ F (K θ) (v.2 θ) - (1 + β) • (circleRotCompCLM ρ v.2) θ) =
    -v.1 • K (circleRotation ρ θ) + fderiv ℝ F (K θ) (v.2 θ) -
      (1 + β) • v.2 (circleRotation ρ θ)
  have h1 : (circleRotCompCLM ρ K) θ = K (circleRotation ρ θ) := rfl
  have h2 : (circleRotCompCLM ρ v.2) θ = v.2 (circleRotation ρ θ) := rfl
  rw [h1, h2, neg_smul, add_sub_assoc]

/-- Candidate Fréchet derivative $D\Psi(\beta, K)$ as a bounded linear operator on
$\mathbb{R} \times C(\mathbb{T}, \mathbb{R}^2)$:
$(\delta, \Delta) \mapsto (-\langle \Delta(0), \eta \rangle, \theta \mapsto -\delta K(\theta + \rho)
+ \mathrm{d}F(K(\theta))\Delta(\theta) - (1 + \beta)\Delta(\theta + \rho))$. -/
noncomputable def circleUnfoldedDerivCLM
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (η : EuclideanSpace ℝ (Fin 2)) (ρ β : ℝ)
    (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    (ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      (ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :=
  (circleUnfoldedDerivL1 η).prod (circleUnfoldedDerivL2 F hF ρ β K)

@[simp, grind =]
lemma circleUnfoldedDerivCLM_fst
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (η : EuclideanSpace ℝ (Fin 2)) (ρ β : ℝ)
    (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))
    (v : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    (circleUnfoldedDerivCLM F hF η ρ β K v).1 = -⟪v.2 0, η⟫_ℝ := by
  simp [circleUnfoldedDerivCLM, circleUnfoldedDerivL1, real_inner_comm]

@[simp, grind =]
lemma circleUnfoldedDerivCLM_snd_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (η : EuclideanSpace ℝ (Fin 2)) (ρ β : ℝ)
    (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))
    (v : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) (θ : UnitAddCircle) :
    (circleUnfoldedDerivCLM F hF η ρ β K v).2 θ =
      -v.1 • K (circleRotation ρ θ) + fderiv ℝ F (K θ) (v.2 θ) -
        (1 + β) • v.2 (circleRotation ρ θ) := by
  simp [circleUnfoldedDerivCLM]

private lemma hasFDerivAt_postcomp_continuousMap
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (K : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    HasFDerivAt
      (fun K' : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦
        (⟨fun θ ↦ F (K' θ), hF.continuous.comp K'.continuous⟩ :
          C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))))
      (circlePointwiseDerivCLM F hF K) K := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (‖K‖ + 1)
  have hF1_cd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) le_rfl
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖K‖ + 1))
    |>.exists_bound_of_continuousOn (hF1_cd.continuous_fderiv one_ne_zero).continuousOn
  have hM₂_nonneg : 0 ≤ M₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ F) 0)).trans
      (hM₂ 0 (Metric.mem_closedBall_self (by positivity)))
  have hDF_lip : ∀ x ∈ B, ∀ y ∈ B, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ M₂ * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hF1_cd.differentiable one_ne_zero z) hM₂ hy hx
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hM2_pos : 0 < M₂ + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))
    (lt_min zero_lt_one (div_pos hc hM2_pos))] with Δ hΔ
  rw [mem_ball_zero_iff] at hΔ
  have hΔ1 : ‖Δ‖ < 1 := lt_of_lt_of_le hΔ (min_le_left _ _)
  have hΔc : ‖Δ‖ < c / (M₂ + 1) := lt_of_lt_of_le hΔ (min_le_right _ _)
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg Δ))]; intro θ
  have hsub_pt :
      (⟨fun θ ↦ F ((K + Δ) θ), hF.continuous.comp (K + Δ).continuous⟩ -
          ⟨fun θ ↦ F (K θ), hF.continuous.comp K.continuous⟩ -
          (circlePointwiseDerivCLM F hF K) Δ : C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) θ =
        F (K θ + Δ θ) - F (K θ) - fderiv ℝ F (K θ) (Δ θ) := by
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_add, Pi.add_apply, circlePointwiseDerivCLM_apply]
  rw [hsub_pt]
  have hKθ : K θ ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (K.norm_coe_le_norm θ).trans (by linarith)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, K θ + t • Δ θ ∈ B := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖K θ + t • Δ θ‖ ≤ ‖K θ‖ + ‖t • Δ θ‖ := norm_add_le _ _
      _ = ‖K θ‖ + |t| * ‖Δ θ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖K‖ + 1 * ‖Δ‖ := add_le_add (K.norm_coe_le_norm θ)
          (mul_le_mul ((abs_of_nonneg ht.1).symm ▸ ht.2) (Δ.norm_coe_le_norm θ)
            (norm_nonneg _) zero_le_one)
      _ ≤ ‖K‖ + 1 := by linarith
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ F (K θ + t • Δ θ) - t • fderiv ℝ F (K θ) (Δ θ)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ F (K θ + t • Δ θ) (Δ θ) - fderiv ℝ F (K θ) (Δ θ)) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ K θ + s • Δ θ) (Δ θ) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s • Δ θ) ((1 : ℝ) • Δ θ) t :=
        (hasDerivAt_id t).smul_const (Δ θ)
      rw [one_smul] at h0; exact h0.const_add (K θ)
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F (K θ) (Δ θ))
        (fderiv ℝ F (K θ) (Δ θ)) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F (K θ) (Δ θ))
          ((1 : ℝ) • fderiv ℝ F (K θ) (Δ θ)) t :=
        (hasDerivAt_id t).smul_const (fderiv ℝ F (K θ) (Δ θ))
      rwa [one_smul] at h0
    exact ((hF.differentiable two_ne_zero (K θ + t • Δ θ)).hasFDerivAt.comp_hasDerivAt
      t hline).sub hlin
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (K θ + t • Δ θ) (Δ θ) - fderiv ℝ F (K θ) (Δ θ)‖ ≤ M₂ * ‖Δ‖ ^ 2 := fun t ht ↦ by
    calc ‖fderiv ℝ F (K θ + t • Δ θ) (Δ θ) - fderiv ℝ F (K θ) (Δ θ)‖
        = ‖(fderiv ℝ F (K θ + t • Δ θ) - fderiv ℝ F (K θ)) (Δ θ)‖ := rfl
      _ ≤ ‖fderiv ℝ F (K θ + t • Δ θ) - fderiv ℝ F (K θ)‖ * ‖Δ θ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖(K θ + t • Δ θ) - K θ‖) * ‖Δ‖ :=
          mul_le_mul (hDF_lip _ (hseg t ht) _ hKθ) (Δ.norm_coe_le_norm θ)
            (norm_nonneg _) (mul_nonneg hM₂_nonneg (norm_nonneg _))
      _ = M₂ * (|t| * ‖Δ θ‖) * ‖Δ‖ := by
          simp [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_assoc]
      _ ≤ M₂ * (1 * ‖Δ‖) * ‖Δ‖ := by
          have h1 : |t| * ‖Δ θ‖ ≤ 1 * ‖Δ‖ :=
            mul_le_mul ((abs_of_nonneg ht.1).symm ▸ ht.2) (Δ.norm_coe_le_norm θ)
              (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 hM₂_nonneg) (norm_nonneg _)
      _ = M₂ * ‖Δ‖ ^ 2 := by rw [one_mul, sq]; ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg_bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hmvt' : ‖F (K θ + Δ θ) - F (K θ) - fderiv ℝ F (K θ) (Δ θ)‖ ≤ M₂ * ‖Δ‖ ^ 2 := by
    have hdiff : g 1 - g 0 = F (K θ + Δ θ) - F (K θ) - fderiv ℝ F (K θ) (Δ θ) := by
      simp only [g, one_smul, zero_smul, add_zero, sub_zero]; abel
    rw [← hdiff]; simpa using hmvt
  calc ‖F (K θ + Δ θ) - F (K θ) - fderiv ℝ F (K θ) (Δ θ)‖ ≤ M₂ * ‖Δ‖ ^ 2 := hmvt'
    _ = (M₂ * ‖Δ‖) * ‖Δ‖ := by rw [sq]; ring
    _ ≤ ((M₂ + 1) * (c / (M₂ + 1))) * ‖Δ‖ := by gcongr; linarith
    _ = c * ‖Δ‖ := by rw [mul_div_cancel₀ _ hM2_pos.ne']

/-- **Banach-space Fréchet differentiability of $\Psi$**: for $F \in C^2$, `circleUnfoldedOp`
is Fréchet differentiable at every $(\beta, K) \in \mathbb{R} \times C(\mathbb{T}, \mathbb{R}^2)$
with derivative `circleUnfoldedDerivCLM`. -/
theorem hasFDerivAt_circleUnfoldedOp
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ 2 F)
    (pBar η : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) :
    HasFDerivAt (circleUnfoldedOp F hF.continuous pBar η ρ)
      (circleUnfoldedDerivCLM F hF η ρ p.1 p.2) p := by
  have hfst : HasFDerivAt
      (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦ ⟪pBar - q.2 0, η⟫_ℝ)
      (circleUnfoldedDerivL1 η) p := by
    have hL : HasFDerivAt
        (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦ -⟪q.2 0, η⟫_ℝ)
        (circleUnfoldedDerivL1 η) p := by
      have heq : (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦ -⟪q.2 0, η⟫_ℝ) =
          circleUnfoldedDerivL1 η := by ext q; simp [circleUnfoldedDerivL1, real_inner_comm]
      rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
    refine (((hasFDerivAt_const ⟪pBar, η⟫_ℝ p).add hL).congr_fderiv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by
        change ⟪pBar - q.2 0, η⟫_ℝ = ⟪pBar, η⟫_ℝ + -⟪q.2 0, η⟫_ℝ
        rw [inner_sub_left, sub_eq_add_neg])
  have hsnd_post : HasFDerivAt
      (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦
        (⟨fun θ ↦ F (q.2 θ), hF.continuous.comp q.2.continuous⟩ :
          C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))))
      ((circlePointwiseDerivCLM F hF p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))) p :=
    (hasFDerivAt_postcomp_continuousMap F hF p.2).comp p hasFDerivAt_snd
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))
  have hsnd_bilin : HasFDerivAt
      (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦
        (1 + q.1) • circleRotCompCLM ρ q.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (circleRotCompCLM ρ p.2)).comp
          (ContinuousLinearMap.fst ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) +
        ((1 + p.1) • circleRotCompCLM ρ).comp
          (ContinuousLinearMap.snd ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))) p := by
    have h1 : HasFDerivAt (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦ 1 + q.1)
        (ContinuousLinearMap.fst ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2))) p :=
      ((hasFDerivAt_const (1 : ℝ) p).add (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt).congr_fderiv
        (by simp)
    have h2 : HasFDerivAt
        (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦ circleRotCompCLM ρ q.2)
        ((circleRotCompCLM ρ).comp
          (ContinuousLinearMap.snd ℝ ℝ C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)))) p :=
      ((circleRotCompCLM ρ).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
    refine (B.hasFDerivAt_of_bilinear h1 h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ContinuousMap.ext fun θ ↦ ?_
    change (1 + p.1) • v.2 (circleRotation ρ θ) + v.1 • p.2 (circleRotation ρ θ) =
      v.1 • p.2 (circleRotation ρ θ) + (1 + p.1) • v.2 (circleRotation ρ θ)
    rw [add_comm]
  have hsnd : HasFDerivAt
      (fun q : ℝ × C(UnitAddCircle, EuclideanSpace ℝ (Fin 2)) ↦
        (circleUnfoldedOp F hF.continuous pBar η ρ q).2)
      (circleUnfoldedDerivL2 F hF ρ p.1 p.2) p := by
    refine ((hsnd_post.sub hsnd_bilin).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ContinuousMap.ext fun θ ↦ rfl)
    refine ContinuousLinearMap.ext fun v ↦ ContinuousMap.ext fun θ ↦ ?_
    rw [circleUnfoldedDerivL2_apply]
    simp only [FunLike.coe_sub, ContinuousLinearMap.coe_comp, FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousMap.coe_sub, ContinuousMap.coe_add, ContinuousMap.coe_smul,
      circlePointwiseDerivCLM_apply]
    have hrot1 : (circleRotCompCLM ρ p.2) θ = p.2 (circleRotation ρ θ) := rfl
    have hrot2 : (circleRotCompCLM ρ v.2) θ = v.2 (circleRotation ρ θ) := rfl
    rw [hrot1, hrot2, neg_smul]
    abel
  exact hfst.prodMk hsnd

/-- Fourier shift representation on `UnitAddCircle`: shifting by `ρ` in angle space corresponds
to applying `DiscreteConvolution.AddLpOneAlgebra.shiftMultiplier 1 ρ`. -/
theorem fourierSynthesis_unit_shiftMultiplier_eq_circleRotation
    (ρ : ℝ) (a : DiscreteConvolution.AddLpOneAlgebra ℤ) (θ : UnitAddCircle) :
    AddCircle.fourierSynthesis (1 : ℝ) (DiscreteConvolution.AddLpOneAlgebra.shiftMultiplier 1 ρ a)
        θ = AddCircle.fourierSynthesis (1 : ℝ) a (circleRotation ρ θ) := by
  rw [AddCircle.fourierSynthesis_shiftMultiplier]
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_coe, add_comm]; rfl

/-- Evaluation of a unit-period Fourier series at `θ = 0` equals the $\ell^1$ sum of its
coefficients. -/
theorem fourierSynthesis_unit_eval_zero (a : DiscreteConvolution.AddLpOneAlgebra ℤ) :
    AddCircle.fourierSynthesis (1 : ℝ) a (0 : UnitAddCircle) = ∑' n : ℤ, a.ofConv n := by
  rw [AddCircle.fourierSynthesis_apply]; refine tsum_congr fun n ↦ ?_; simp

/-- Fourier coefficient expansion of the phase condition $\langle \bar{p} - K(0), \eta \rangle$
for two planar component sequences `a b : AddLpOneAlgebra ℤ`. -/
theorem paramPhaseDefect_fourierSynthesis_re (pBar η : ℝ × ℝ)
    (a b : DiscreteConvolution.AddLpOneAlgebra ℤ) :
    paramPhaseDefect pBar η
        (fun θ ↦ ((AddCircle.fourierSynthesis (1 : ℝ) a (θ : UnitAddCircle)).re,
          (AddCircle.fourierSynthesis (1 : ℝ) b (θ : UnitAddCircle)).re)) =
      pBar.1 * η.1 + pBar.2 * η.2 -
        ∑' n : ℤ, (η.1 * (a.ofConv n).re + η.2 * (b.ofConv n).re) := by
  have hsumC_a : Summable (fun n : ℤ ↦ a.ofConv n) :=
    (DiscreteConvolution.AddLpOneAlgebra.summable_norm_ofConv a).of_norm_bounded_eventually
      (Eventually.of_forall fun _ ↦ by simp)
  have hsumC_b : Summable (fun n : ℤ ↦ b.ofConv n) :=
    (DiscreteConvolution.AddLpOneAlgebra.summable_norm_ofConv b).of_norm_bounded_eventually
      (Eventually.of_forall fun _ ↦ by simp)
  have ha0 : (AddCircle.fourierSynthesis (1 : ℝ) a ((0 : ℝ) : UnitAddCircle)).re =
      ∑' n : ℤ, (a.ofConv n).re := by
    change (AddCircle.fourierSynthesis (1 : ℝ) a (0 : UnitAddCircle)).re = _
    rw [fourierSynthesis_unit_eval_zero]; exact Complex.re_tsum hsumC_a
  have hb0 : (AddCircle.fourierSynthesis (1 : ℝ) b ((0 : ℝ) : UnitAddCircle)).re =
      ∑' n : ℤ, (b.ofConv n).re := by
    change (AddCircle.fourierSynthesis (1 : ℝ) b (0 : UnitAddCircle)).re = _
    rw [fourierSynthesis_unit_eval_zero]; exact Complex.re_tsum hsumC_b
  rw [paramPhaseDefect_apply, planarDot_apply, Prod.fst_sub, Prod.snd_sub, ha0, hb0]
  have hcomb : (∑' n : ℤ, (η.1 * (a.ofConv n).re + η.2 * (b.ofConv n).re)) =
      η.1 * (∑' n : ℤ, (a.ofConv n).re) + η.2 * (∑' n : ℤ, (b.ofConv n).re) := by
    have h1 : (∑' n : ℤ, (η.1 * (a.ofConv n).re + η.2 * (b.ofConv n).re)) =
        (∑' n : ℤ, η.1 * (a.ofConv n).re) + ∑' n : ℤ, η.2 * (b.ofConv n).re :=
      ((Complex.reCLM.summable hsumC_a).mul_left η.1).tsum_add
        ((Complex.reCLM.summable hsumC_b).mul_left η.2)
    rw [h1, tsum_mul_left, tsum_mul_left]
  rw [hcomb]; ring

end BanachNewton


end Papers.arxiv_2306_16597
