module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v2,
   https://arxiv.org/abs/2308.08426v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.Gradient

/-!
# Implicit Function Theorem, Unconstrained Optimization, and Bilevel Hypergradients

Banach-space parametric implicit function theorem, implicit differentiation of unconstrained $C^2$
minimization problems, bilevel hypergradient chain rule, and quadratic imitation loss gradient from
Section 3 of Oshin, Almubarak, and Theodorou, *Differentiable Robust Model Predictive Control*
(`arXiv:2308.08426v2`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_08426.implicit_function_theorem`,
  `Papers.arxiv_2308_08426.unconstrained_min_implicit_derivative`: parametric implicit function
  theorem and unconstrained $C^2$ minimization implicit derivative.
- `Papers.arxiv_2308_08426.hasGradientAt_bilevelLoss`,
  `Papers.arxiv_2308_08426.imitationLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_imitationLoss`: bilevel hypergradient chain rule and
  quadratic imitation loss gradient.

## Source correspondence

In `sections/3_doc.tex`:
- , :
  `Papers.arxiv_2308_08426.implicit_function_theorem`,
  `Papers.arxiv_2308_08426.unconstrained_min_implicit_derivative`.
- , :
  `Papers.arxiv_2308_08426.hasGradientAt_bilevelLoss`,
  `Papers.arxiv_2308_08426.imitationLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_imitationLoss`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal Ring Topology

section SliceHelpers
variable {Z Θ W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma hasFDerivAt_fst_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun z' ↦ F (z', θ)) (fderiv ℝ F (z, θ) ∘L .inl ℝ Z Θ) z :=
  hF.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z))

private lemma hasFDerivAt_snd_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun θ' ↦ F (z, θ')) (fderiv ℝ F (z, θ) ∘L .inr ℝ Z Θ) θ :=
  hF.hasFDerivAt.comp θ ((hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ))
end SliceHelpers

section ImplicitFunction
private lemma isUnit_iff_isInvertible_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Z →L[ℝ] Z} : IsUnit A ↔ A.IsInvertible :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv ℝ Z u, hu⟩,
   fun ⟨e, he⟩ ↦ he ▸ ((ContinuousLinearEquiv.unitsEquiv ℝ Z).symm e).isUnit⟩

/-- Parametric Banach-space implicit function theorem on `Z × Θ → Z`: if `F` is $C^1$,
`F (z₀, θ₀) = 0`, and `∂_z F(z₀, θ₀)` is invertible, there exists a local $C^1$ implicit branch
`zStar` around `θ₀` with `zStar θ₀ = z₀`, `F(zStar θ, θ) = 0`, and
`D zStar(θ) = -(∂_z F(zStar θ, θ))⁻¹ ∘ ∂_θ F(zStar θ, θ)`. -/
theorem implicit_function_theorem {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {F : Z × Θ → Z}
    (hF : ContDiff ℝ 1 F) {z₀ : Z} {θ₀ : Θ} (hzero : F (z₀, θ₀) = 0)
    (hinv : (fderiv ℝ (fun z ↦ F (z, θ₀)) z₀).IsInvertible) :
    ∃ zStar : Θ → Z, zStar θ₀ = z₀ ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      ∀ᶠ θ in 𝓝 θ₀, F (zStar θ, θ) = 0 ∧
        (fderiv ℝ (fun z ↦ F (z, θ)) (zStar θ)).IsInvertible ∧
        HasFDerivAt zStar (-(fderiv ℝ (fun z ↦ F (z, θ)) (zStar θ)).inverse ∘L
          fderiv ℝ (fun θ' ↦ F (zStar θ, θ')) θ) θ := by
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · exact ⟨fun _ ↦ z₀, rfl, contDiffAt_const, Eventually.of_forall fun θ ↦
      ⟨Subsingleton.elim _ _, ⟨ContinuousLinearEquiv.refl ℝ Z, Subsingleton.elim _ _⟩,
       (hasFDerivAt_const z₀ θ).congr_fderiv (Subsingleton.elim _ _)⟩⟩
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  let A : Z × Θ → Z →L[ℝ] Z := fun p ↦ fderiv ℝ F p ∘L .inl ℝ Z Θ
  let B : Z × Θ → Θ →L[ℝ] Z := fun p ↦ fderiv ℝ F p ∘L .inr ℝ Z Θ
  have hA_eq (z : Z) (θ : Θ) : fderiv ℝ (fun z' ↦ F (z', θ)) z = A (z, θ) :=
    (hasFDerivAt_fst_slice (hFd (z, θ))).fderiv
  have hB_eq (z : Z) (θ : Θ) : fderiv ℝ (fun θ' ↦ F (z, θ')) θ = B (z, θ) :=
    (hasFDerivAt_snd_slice (hFd (z, θ))).fderiv
  have hA_c : Continuous A := (ContinuousLinearMap.compL ℝ Z (Z × Θ) Z |>.flip
    (.inl ℝ Z Θ)).continuous.comp (hF.continuous_fderiv one_ne_zero)
  have hB_c : Continuous B := (ContinuousLinearMap.compL ℝ Θ (Z × Θ) Z |>.flip
    (.inr ℝ Z Θ)).continuous.comp (hF.continuous_fderiv one_ne_zero)
  obtain ⟨e₀, he₀⟩ := hinv
  have he₀A : (e₀ : Z →L[ℝ] Z) = A (z₀, θ₀) := he₀.trans (hA_eq z₀ θ₀)
  set N₀ : ℝ≥0 := ‖(e₀.symm : Z →L[ℝ] Z)‖₊
  have hNpos : 0 < N₀ := e₀.subsingleton_or_nnNorm_symm_pos.resolve_left (not_subsingleton Z)
  set c : ℝ≥0 := N₀⁻¹ / 2
  have hc_lt : c < N₀⁻¹ := NNReal.half_lt_self (inv_ne_zero hNpos.ne')
  have hA_nhds : ∀ᶠ p : Z × Θ in 𝓝 (z₀, θ₀), ‖A p - (e₀ : Z →L[ℝ] Z)‖₊ ≤ c := by
    have h1 : Tendsto (fun p ↦ ‖A p - (e₀ : Z →L[ℝ] Z)‖) (𝓝 (z₀, θ₀)) (𝓝 0) := by
      simpa [he₀A] using (hA_c.tendsto (z₀, θ₀)).sub_const (e₀ : Z →L[ℝ] Z) |>.norm
    exact (h1.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c))).mono fun _ hp ↦ hp
  rw [nhds_prod_eq, eventually_prod_iff] at hA_nhds
  obtain ⟨sZ, hsZ, sΘ, hsΘ, hbd⟩ := hA_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hsZ
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hsΘ
  have happrox {θ : Θ} (hθ : θ ∈ Metric.ball θ₀ δ) :
      ApproximatesLinearOn (fun z ↦ F (z, θ)) (e₀ : Z →L[ℝ] Z) (Metric.ball z₀ r) c := by
    refine LipschitzOnWith.approximatesLinearOn <| Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (hasFDerivAt_fst_slice (hFd (z, θ))).differentiableAt.sub e₀.differentiableAt)
      (fun z hz ↦ ?_) (convex_ball z₀ r)
    rw [((hasFDerivAt_fst_slice (hFd (z, θ))).sub (e₀ : Z →L[ℝ] Z).hasFDerivAt).fderiv]
    exact hbd (hr_sub hz) (hδ_sub hθ)
  let eH {θ : Θ} (hθ : θ ∈ Metric.ball θ₀ δ) := (happrox hθ).toOpenPartialHomeomorph
    (fun z ↦ F (z, θ)) (Metric.ball z₀ r) (Or.inr hc_lt) Metric.isOpen_ball
  let ρ : ℝ := ((N₀ : ℝ)⁻¹ - c) * (r / 2)
  have hρ_pos : 0 < ρ := mul_pos (sub_pos.mpr hc_lt) (half_pos hr_pos)
  let U₀ : Set Θ := Metric.ball θ₀ δ ∩ {θ | ‖F (z₀, θ)‖ < ρ}
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.inter <|
    isOpen_lt (hF.continuous.comp (continuous_const.prodMk continuous_id)).norm continuous_const
  have hθ₀_U₀ : θ₀ ∈ U₀ := ⟨Metric.mem_ball_self hδ_pos, by simp [hzero, hρ_pos]⟩
  classical
  let zStar : Θ → Z := fun θ ↦ if hθ : θ ∈ Metric.ball θ₀ δ then (eH hθ).symm 0 else z₀
  have hz₀_eq : zStar θ₀ = z₀ := by
    have hθ₀ : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ_pos
    simp only [zStar, hθ₀, ↓reduceDIte]
    exact (congrArg _ hzero.symm).trans ((eH hθ₀).left_inv (Metric.mem_ball_self hr_pos))
  have hz_mem {θ : Θ} (hθU : θ ∈ U₀) : zStar θ ∈ Metric.ball z₀ r ∧ F (zStar θ, θ) = 0 := by
    obtain ⟨hθ, hFθ⟩ := hθU; simp only [zStar, hθ, ↓reduceDIte]
    have h0_tgt := (happrox hθ).closedBall_subset_target (Or.inr hc_lt) Metric.isOpen_ball
      (by positivity) (Metric.closedBall_subset_ball (half_lt_self hr_pos))
      (by rw [Metric.mem_closedBall, dist_zero_left]; exact hFθ.le)
    exact ⟨(eH hθ).map_target h0_tgt, (eH hθ).right_inv h0_tgt⟩
  set K : ℝ≥0 := (N₀⁻¹ - c)⁻¹
  have hz_lip {θ₁ θ₂ : Θ} (h₁ : θ₁ ∈ U₀) (h₂ : θ₂ ∈ U₀) :
      ‖zStar θ₂ - zStar θ₁‖ ≤ K * ‖F (zStar θ₁, θ₂) - F (zStar θ₁, θ₁)‖ := by
    simpa only [Subtype.dist_eq, domRestrict_apply, (hz_mem h₂).2, (hz_mem h₁).2, sub_zero,
      dist_eq_norm, zero_sub, norm_neg] using ((happrox h₂.1).antilipschitzWith
        (Or.inr hc_lt)).le_mul_dist ⟨zStar θ₂, (hz_mem h₂).1⟩ ⟨zStar θ₁, (hz_mem h₁).1⟩
  have hz_bigO {θ₁ : Θ} (h₁ : θ₁ ∈ U₀) : (fun θ ↦ zStar θ - zStar θ₁) =O[𝓝 θ₁] (· - θ₁) :=
    (Asymptotics.isBigO_iff.mpr ⟨K, eventually_of_mem (hU₀_open.mem_nhds h₁) fun θ hθ ↦
      hz_lip h₁ hθ⟩).trans (hasFDerivAt_snd_slice (hFd (zStar θ₁, θ₁))).isBigO_sub
  have hz_cont {θ₁ : Θ} (h₁ : θ₁ ∈ U₀) : ContinuousAt zStar θ₁ :=
    continuousAt_def.mpr <| tendsto_sub_nhds_zero_iff.mp <|
      (hz_bigO h₁).trans_tendsto (tendsto_sub_nhds_zero_iff.mpr tendsto_id)
  let V : Set Θ := U₀ ∩ (fun θ ↦ A (zStar θ, θ)) ⁻¹' {T : Z →L[ℝ] Z | IsUnit T}
  have hA₀_u : (fun θ ↦ A (zStar θ, θ)) θ₀ ∈ {T : Z →L[ℝ] Z | IsUnit T} := by
    change IsUnit (A (zStar θ₀, θ₀))
    rw [hz₀_eq, ← he₀A]
    exact isUnit_iff_isInvertible_clm.mpr ⟨e₀, rfl⟩
  have hV_nhds : V ∈ 𝓝 θ₀ := inter_mem (hU₀_open.mem_nhds hθ₀_U₀) <|
    (hA_c.continuousAt.comp ((hz_cont hθ₀_U₀).prodMk_nhds continuousAt_id)).preimage_mem_nhds
      (Units.isOpen.mem_nhds hA₀_u)
  obtain ⟨W, hWV, hW_open, hθ₀_W⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hhasFD {θ₁ : Θ} (hθ₁W : θ₁ ∈ W) :
      HasFDerivAt zStar (-(A (zStar θ₁, θ₁)).inverse ∘L B (zStar θ₁, θ₁)) θ₁ := by
    obtain ⟨h₁U, h₁Unit⟩ := hWV hθ₁W
    have h₁Inv : (A (zStar θ₁, θ₁)).IsInvertible := isUnit_iff_isInvertible_clm.mp h₁Unit
    set z₁ := zStar θ₁
    have hDF : HasFDerivAt F ((A (z₁, θ₁)).coprod (B (z₁, θ₁))) (z₁, θ₁) :=
      (hFd (z₁, θ₁)).hasFDerivAt.congr_fderiv (by ext x <;> simp [A, B])
    have ho₁ := (hasFDerivAt_iff_isLittleO.mp hDF).comp_tendsto
      ((hz_cont h₁U).prodMk_nhds tendsto_id)
    have ho₂ : (fun θ ↦ F (zStar θ, θ) - F (z₁, θ₁) -
        (A (z₁, θ₁) (zStar θ - z₁) + B (z₁, θ₁) (θ - θ₁))) =o[𝓝 θ₁] (· - θ₁) := by
      simpa only [Function.comp_def, id_eq, Prod.fst_sub, Prod.snd_sub,
        ContinuousLinearMap.coprod_apply] using ho₁.trans_isBigO
          ((hz_bigO h₁U).prod_left (Asymptotics.isBigO_refl _ _))
    have ho₃ : (fun θ ↦ -(A (z₁, θ₁) (zStar θ - z₁) + B (z₁, θ₁) (θ - θ₁))) =o[𝓝 θ₁] (· - θ₁) :=
      ho₂.congr' (eventually_of_mem (hW_open.mem_nhds hθ₁W) fun θ hθW ↦ by
        dsimp only; rw [(hz_mem (hWV hθW).1).2, (hz_mem h₁U).2, sub_self, zero_sub]) .rfl
    exact hasFDerivAt_iff_isLittleO.mpr <|
      (((A (z₁, θ₁)).inverse.isBigO_comp _ (𝓝 θ₁)).trans_isLittleO ho₃.neg_left).congr'
        (Eventually.of_forall fun θ ↦ by
          simp only [z₁, ContinuousLinearMap.comp_apply, neg_apply, map_neg, map_add, map_sub,
            h₁Inv.inverse_apply_self]; abel) .rfl
  refine ⟨zStar, hz₀_eq, contDiffAt_one_iff.mpr ⟨_, W, hW_open.mem_nhds hθ₀_W,
    fun θ₁ hθ₁W ↦ ?_, fun _ hθ ↦ hhasFD hθ⟩, ?_⟩
  · obtain ⟨h₁U, ⟨u₁, hu₁⟩⟩ := hWV hθ₁W; dsimp only at hu₁
    have hinv_c : ContinuousAt (ContinuousLinearMap.inverse : (Z →L[ℝ] Z) → Z →L[ℝ] Z)
        (A (zStar θ₁, θ₁)) := by
      rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hu₁]
      exact NormedRing.inverse_continuousAt u₁
    have hp : ContinuousAt (fun θ ↦ (zStar θ, θ)) θ₁ :=
      (hz_cont h₁U).prodMk_nhds (continuousAt_id' θ₁)
    exact ((ContinuousAt.comp (f := fun θ ↦ A (zStar θ, θ)) hinv_c
      (ContinuousAt.comp (f := fun θ ↦ (zStar θ, θ)) hA_c.continuousAt hp)).neg.clm_comp
      (ContinuousAt.comp (f := fun θ ↦ (zStar θ, θ)) hB_c.continuousAt hp)).continuousWithinAt
  · filter_upwards [hW_open.mem_nhds hθ₀_W] with θ hθW
    exact ⟨(hz_mem (hWV hθW).1).2, (hA_eq _ _).symm ▸ isUnit_iff_isInvertible_clm.mp (hWV hθW).2,
      by simpa only [hA_eq, hB_eq] using hhasFD hθW⟩

private lemma partialGradient_fst_eq_toDual_symm {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} {z : Z} {θ : Θ} (hφ : DifferentiableAt ℝ φ (z, θ)) :
    ∇ (fun z' ↦ φ (z', θ)) z =
      (InnerProductSpace.toDual ℝ Z).symm (fderiv ℝ φ (z, θ) ∘L .inl ℝ Z Θ) := by
  rw [gradient, (hasFDerivAt_fst_slice hφ).fderiv]

private lemma contDiff_one_partialGradient_fst {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (fun p : Z × Θ ↦ ∇ (fun z' ↦ φ (z', p.2)) p.1) := by
  have heq : (fun p : Z × Θ ↦ ∇ (fun z' ↦ φ (z', p.2)) p.1) = fun p ↦
      (InnerProductSpace.toDual ℝ Z).symm
        ((ContinuousLinearMap.compL ℝ Z (Z × Θ) ℝ |>.flip (.inl ℝ Z Θ)) (fderiv ℝ φ p)) :=
    funext fun ⟨z, θ⟩ ↦ partialGradient_fst_eq_toDual_symm (hφ.differentiable (by decide) (z, θ))
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Z).symm.contDiff.comp
    ((ContinuousLinearMap.compL ℝ Z (Z × Θ) ℝ |>.flip (.inl ℝ Z Θ)).contDiff.comp
      (hφ.fderiv_right (m := 1) le_rfl))

/-- Implicit differentiation of an unconstrained $C^2$ minimization problem at a local minimizer
`z₀` of `z ↦ φ (z, θ₀)` whose Hessian `∂_z (∇_z φ)(z₀, θ₀)` is invertible. -/
theorem unconstrained_min_implicit_derivative {Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Z × Θ → ℝ} (hφ : ContDiff ℝ 2 φ) {z₀ : Z} {θ₀ : Θ}
    (hmin : IsLocalMin (fun z ↦ φ (z, θ₀)) z₀)
    (hinv : (fderiv ℝ (fun z ↦ ∇ (fun z' ↦ φ (z', θ₀)) z) z₀).IsInvertible) :
    ∃ zStar : Θ → Z, zStar θ₀ = z₀ ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      ∀ᶠ θ in 𝓝 θ₀, ∇ (fun z ↦ φ (z, θ)) (zStar θ) = 0 ∧
        (fderiv ℝ (fun z ↦ ∇ (fun z' ↦ φ (z', θ)) z) (zStar θ)).IsInvertible ∧
        HasFDerivAt zStar (-(fderiv ℝ (fun z ↦ ∇ (fun z' ↦ φ (z', θ)) z) (zStar θ)).inverse ∘L
          fderiv ℝ (fun θ' ↦ ∇ (fun z ↦ φ (z, θ')) (zStar θ)) θ) θ :=
  implicit_function_theorem (F := fun p : Z × Θ ↦ ∇ (fun z' ↦ φ (z', p.2)) p.1)
    (contDiff_one_partialGradient_fst hφ)
    (TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero) hinv

/-- Bilevel hypergradient chain rule: `∇_θ (L ∘ τStar)(θ) = (DτStar(θ))† (∇ L (τStar θ))`. -/
theorem hasGradientAt_bilevelLoss {T Θ : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {τStar : Θ → T} {J_θ : Θ →L[ℝ] T} {L : T → ℝ} {g_τ : T} {θ : Θ}
    (hτ : HasFDerivAt τStar J_θ θ) (hL : HasGradientAt L g_τ (τStar θ)) :
    HasGradientAt (fun θ' ↦ L (τStar θ')) (J_θ.adjoint g_τ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hL ⊢
  refine (hL.comp θ hτ).congr_fderiv ?_; ext dθ; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic imitation learning loss `L(τ) = ‖τ - τExpert‖^2` on a seminormed trajectory space. -/
def imitationLoss {T : Type*} [SeminormedAddCommGroup T] (τExpert τ : T) : ℝ :=
  ‖τ - τExpert‖ ^ 2

theorem imitationLoss_def {T : Type*} [SeminormedAddCommGroup T] (τExpert τ : T) :
    imitationLoss τExpert τ = ‖τ - τExpert‖ ^ 2 := rfl
@[simp, grind =] lemma imitationLoss_apply {T : Type*} [SeminormedAddCommGroup T] (τExpert τ : T) :
    imitationLoss τExpert τ = ‖τ - τExpert‖ ^ 2 := rfl

/-- Explicit Hilbert-space gradient of `imitationLoss`:
`∇ (imitationLoss τExpert) τ = 2 • (τ - τExpert)`. -/
theorem hasGradientAt_imitationLoss {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [CompleteSpace T] (τExpert τ : T) :
    HasGradientAt (imitationLoss τExpert) ((2 : ℝ) • (τ - τExpert)) τ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : T ↦ w - τExpert) (.id ℝ T) τ :=
    (hasFDerivAt_id τ).sub_const τExpert
  refine hsub.norm_sq.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, nsmul_eq_mul]

end ImplicitFunction

end Papers.arxiv_2308_08426
