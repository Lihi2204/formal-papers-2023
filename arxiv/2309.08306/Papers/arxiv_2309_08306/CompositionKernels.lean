/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Frostman.Multiplier
public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Hitt
public import PaperLib.Analysis.Fourier.HardyComposition

import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Automorphism
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Composition Operators on Toeplitz Kernels and Model Spaces for Inner Multipliers

This module formalizes Section 2.2 of Y. Liang and J. R. Partington, *Cyclic nearly invariant
subspaces for semigroups of isometries* (`main.tex`, lines
248–288), characterizing when the image $C_\varphi(\mathcal{M})$ of a subspace
$\mathcal{M} \subseteq H^2(\mathbb{T})$ (in particular, a Toeplitz kernel $\ker T_F$ or model space
$K_\theta$) under the composition operator $C_\varphi$ induced by a nonconstant inner multiplier
$\varphi \in H^\infty(\mathbb{T})$ is nearly $S^\dagger$-invariant.

On `TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`), an inner multiplier
$\varphi \in H^\infty(\mathbb{T})$ induces a holomorphic self-map $F_{T_\varphi e_0}$ of the open
unit disc $B(0, 1)$ (so that $C_\varphi f = f \circ F_{T_\varphi e_0}$ is well-defined on
$H^2(\mathbb{T})$) if and only if $\varphi$ is nonconstant (`∀ u : Circle, φ ≠ (u : ℂ) • 1`), by
`Hardy.mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier`.

## Main declarations

- **Inner-multiplier composition operators and injectivity**:
  - `Papers.arxiv_2309_08306.compositionOpInner`,
    `Papers.arxiv_2309_08306.compositionOpInner_def`,
    `Papers.arxiv_2309_08306.diskFunction_compositionOpInner`,
    `Papers.arxiv_2309_08306.compositionOpInner_hardyBasis_zero`:
    bounded composition operator $C_\varphi : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ associated to a
    nonconstant inner multiplier $\varphi$.
  - `Papers.arxiv_2309_08306.injective_compositionOpInner`,
    `Papers.arxiv_2309_08306.rank_map_compositionOpInner`:
    injectivity of $C_\varphi$ and preservation of `Module.rank ℂ`.
- **Two-point preimage multiplicity, obstruction at rank $\ge 2$, and automorphism iff**:
  - `Papers.arxiv_2309_08306.ae_exists_ne_diskFunction_eq_of_not_const_of_isInnerMultiplier`:
    area-almost-everywhere existence of distinct preimages in $B(0, 1)$ for non-automorphic
    nonconstant inner multipliers.
  - `Papers.arxiv_2309_08306.not_isNearlyBackwardShiftInvariant_map_compositionOpInner`:
    if $2 \le \mathrm{rank}_{\mathbb{C}}\,\mathcal{M}$ and $\varphi$ is not a disc automorphism,
    then $C_\varphi(\mathcal{M})$ is not nearly $S^\dagger$-invariant.
  - `Papers.arxiv_2309_08306.map_compositionOpInner_ker_toeplitz_ne`,
    `Papers.arxiv_2309_08306.map_compositionOpInner_modelSpace_ne`:
    for non-automorphic $\varphi$, $C_\varphi(\ker T_F)$ is never a Toeplitz kernel when
    $2 \le \mathrm{rank}_{\mathbb{C}}(\ker T_F)$, and $C_\varphi(K_\theta)$ is never a model space
    when $2 \le \mathrm{rank}_{\mathbb{C}}\,K_\theta$.
  - `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_ker_toeplitz_of_bijOn`,
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_modelSpace_of_bijOn`,
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_ker_toeplitz_iff`,
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_modelSpace_iff`:
    for $2 \le \mathrm{rank}_{\mathbb{C}}(\ker T_F)$ (resp.
    $2 \le \mathrm{rank}_{\mathbb{C}}\,K_\theta$), $C_\varphi(\ker T_F)$ (resp.
    $C_\varphi(K_\theta)$) is nearly $S^\dagger$-invariant if and only if $F_{T_\varphi e_0}$ is a
    holomorphic bijection of $B(0, 1)$.
- **Concrete positive, negative, and rank-sharpness witnesses**:
  - `isInnerMultiplier_and_not_bijOn_fourierLp_two`,
    `not_isNearlyBackwardShiftInvariant_map_fourierLp_two_modelSpace_two`,
    `map_fourierLp_two_modelSpace_one_eq_and_isNearlyBackwardShiftInvariant`,
    `isNearlyBackwardShiftInvariant_map_diskAutomorphismMultiplier_modelSpace_two`.

## Source correspondence

- `main.tex`, Subsection 2.2 (lines 248–288):
  - `\label{thm CphiM}` (Theorem 2.11, line 251) and injectivity / dimension preservation in its
    proof (line 273):
    `Papers.arxiv_2309_08306.compositionOpInner`,
    `Papers.arxiv_2309_08306.injective_compositionOpInner`,
    `Papers.arxiv_2309_08306.rank_map_compositionOpInner`,
    `Papers.arxiv_2309_08306.not_isNearlyBackwardShiftInvariant_map_compositionOpInner`.
  - `\label{lem alpha}` (Lemma 2.12, line 259):
    `Papers.arxiv_2309_08306.ae_exists_ne_diskFunction_eq_of_not_const_of_isInnerMultiplier`.
  - `\label{cor TM}` (Corollary 2.13, line 284):
    `Papers.arxiv_2309_08306.map_compositionOpInner_ker_toeplitz_ne`,
    `Papers.arxiv_2309_08306.map_compositionOpInner_modelSpace_ne`.
  - Unlabelled final theorem of Subsection 2.2 (Theorem 2.14, line 287):
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_ker_toeplitz_of_bijOn`,
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_ker_toeplitz_iff`,
    `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_map_modelSpace_iff`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

open Hardy OperatorTheory TauCeti

namespace Papers.arxiv_2309_08306

/-! ### Private disk-function helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, HardySpace.diskFunction_add _ _ hz_lt, ← neg_one_smul ℂ y,
    HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz, sub_self]

private lemma diskFunction_zero_apply (z : ℂ) : (0 : HardySpace).diskFunction z = 0 := by
  rw [show (0 : HardySpace) = (0 : ℂ) • hardyBasis 0 from (zero_smul _ _).symm,
    HardySpace.diskFunction_smul, zero_mul]

private lemma not_const_diskFunction_of_isInnerMultiplier {φ : LinfT} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) {c : ℂ}
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) 1, (toeplitz φ (hardyBasis 0)).diskFunction z = c) : False := by
  have hmaps := (mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mpr hnc
  have hc_lt : ‖c‖ < 1 := by
    rw [← hc 0 (mem_ball_self zero_lt_one)]
    exact mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  have heq : toeplitz φ (hardyBasis 0) = c • hardyBasis 0 :=
    ext_diskFunction fun z hz ↦ by
      rw [hc z hz, HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero,
        mul_one]
  have hnorm : ‖toeplitz φ (hardyBasis 0)‖ = ‖c‖ := by
    rw [heq, norm_smul, hardyBasis.orthonormal.1 0, mul_one]
  rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hφ, hardyBasis.orthonormal.1 0] at hnorm
  linarith

/-! ### Composition operators induced by nonconstant inner multipliers -/

section CompositionOpInner

/-- The bounded composition operator $C_\varphi : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ induced by a
nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$, acting on disk functions by
$(C_\varphi f)(z) = F_f(F_{T_\varphi e_0}(z))$ for all $z \in B(0, 1)$. -/
def compositionOpInner (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    HardySpace →L[ℂ] HardySpace :=
  HardySpace.compositionOp (toeplitz φ (hardyBasis 0)).diskFunction
    (toeplitz φ (hardyBasis 0)).differentiableOn_diskFunction
    ((mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mpr hnc)

/-- Explicit construction of `Papers.arxiv_2309_08306.compositionOpInner` via
`TauCeti.HardySpace.compositionOp`. -/
theorem compositionOpInner_def (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    compositionOpInner φ hφ hnc =
      HardySpace.compositionOp (toeplitz φ (hardyBasis 0)).diskFunction
        (toeplitz φ (hardyBasis 0)).differentiableOn_diskFunction
        ((mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mpr hnc) :=
  (rfl)

/-- Pointwise disk-function evaluation of `Papers.arxiv_2309_08306.compositionOpInner` on
$B(0, 1)$. -/
@[simp, grind =]
theorem diskFunction_compositionOpInner (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (f : HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (compositionOpInner φ hφ hnc f).diskFunction z =
      f.diskFunction ((toeplitz φ (hardyBasis 0)).diskFunction z) :=
  HardySpace.diskFunction_compositionOp _ _ f hz

/-- Every inner-multiplier composition operator fixes the constant Hardy basis vector $e_0$. -/
@[simp]
theorem compositionOpInner_hardyBasis_zero (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    compositionOpInner φ hφ hnc (hardyBasis 0) = hardyBasis 0 :=
  ext_diskFunction fun z hz ↦ by
    rw [diskFunction_compositionOpInner φ hφ hnc _ hz, HardySpace.diskFunction_hardyBasis,
      HardySpace.diskFunction_hardyBasis, pow_zero, pow_zero]

/-- For every nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$, the composition
operator `Papers.arxiv_2309_08306.compositionOpInner φ hφ hnc` is injective on
`TauCeti.HardySpace`. -/
theorem injective_compositionOpInner {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    Function.Injective (compositionOpInner φ hφ hnc) := by
  intro f₁ f₂ hfeq
  rw [← sub_eq_zero]
  set f : HardySpace := f₁ - f₂
  have hf_comp : compositionOpInner φ hφ hnc f = 0 := by
    rw [map_sub, hfeq, sub_self]
  refine (HardySpace.eqOn_diskFunction_zero_iff f).mp ?_
  set F : ℂ → ℂ := (toeplitz φ (hardyBasis 0)).diskFunction
  have hmaps : MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mpr hnc
  set w₀ : ℂ := F 0
  have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
  rcases (f.analyticOnNhd_diskFunction w₀ hw₀).eventually_eq_zero_or_eventually_ne_zero with
    hf_zero | hf_ne
  · exact f.analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hw₀ hf_zero
  · exfalso
    let G : ℂ → ℂ := fun z ↦ F z - w₀
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1) :=
      (toeplitz φ (hardyBasis 0)).analyticOnNhd_diskFunction.sub analyticOnNhd_const
    rcases (hG_an 0 (mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero with
      hG_zero | hG_ne
    · have hG_eq := hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hG_zero
      exact not_const_diskFunction_of_isInnerMultiplier hφ hnc fun z hz ↦ sub_eq_zero.mp (hG_eq hz)
    · have hF_cont : ContinuousAt F 0 :=
        ((toeplitz φ (hardyBasis 0)).analyticOnNhd_diskFunction 0
          (mem_ball_self zero_lt_one)).continuousAt
      have htend : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝[≠] w₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F
          (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
          (hG_ne.mono fun z hz ↦ sub_ne_zero.mp hz)
      have hev : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
          z ∈ Metric.ball (0 : ℂ) 1 ∧ f.diskFunction (F z) ≠ 0 :=
        Filter.Eventually.and
          (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
          (htend.eventually hf_ne)
      obtain ⟨z, hz_ball, hfz_ne⟩ := hev.exists
      have hfz_zero : f.diskFunction (F z) = 0 := by
        rw [← diskFunction_compositionOpInner φ hφ hnc f hz_ball, hf_comp, diskFunction_zero_apply]
      exact hfz_ne hfz_zero

/-- For every nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$ and submodule
$M \subseteq H^2(\mathbb{T})$, `Papers.arxiv_2309_08306.compositionOpInner φ hφ hnc` preserves
the `ℂ`-rank of $M$.
-/
theorem rank_map_compositionOpInner {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (M : Submodule ℂ HardySpace) :
    Module.rank ℂ (M.map (compositionOpInner φ hφ hnc).toLinearMap) = Module.rank ℂ M :=
  rank_map_eq (injective_compositionOpInner hφ hnc) M

end CompositionOpInner

/-! ### Non-automorphic preimage multiplicity and failure of near $S^\dagger$-invariance -/

section NonAutomorphicObstruction

/-- For any nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$ whose disk function is
not a holomorphic bijection of $B(0, 1)$ onto $B(0, 1)$, area-almost every $\zeta \in B(0, 1)$ has
at least two distinct preimages $\alpha \ne \beta$ in $B(0, 1)$ under $F_{T_\varphi e_0}$. -/
theorem ae_exists_ne_diskFunction_eq_of_not_const_of_isInnerMultiplier
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hnbij : ¬ BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∃ α ∈ Metric.ball (0 : ℂ) 1, ∃ β ∈ Metric.ball (0 : ℂ) 1, α ≠ β ∧
        (toeplitz φ (hardyBasis 0)).diskFunction α = ζ ∧
        (toeplitz φ (hardyBasis 0)).diskFunction β = ζ :=
  ae_exists_ne_diskFunction_eq_of_isInnerMultiplier hφ
    ((mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mpr hnc) hnbij

/-- Let $M \subseteq H^2(\mathbb{T})$ be a subspace with $2 \le \mathrm{rank}_{\mathbb{C}}\,M$, and
let $\varphi \in H^\infty(\mathbb{T})$ be a nonconstant inner multiplier whose disk function is not
a holomorphic bijection of $B(0, 1)$ onto $B(0, 1)$. Then $C_\varphi(M)$ is not nearly
$S^\dagger$-invariant. -/
theorem not_isNearlyBackwardShiftInvariant_map_compositionOpInner
    {M : Submodule ℂ HardySpace} (hrank : 2 ≤ Module.rank ℂ M)
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hnbij : ¬ BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ¬ IsNearlyBackwardShiftInvariant (M.map (compositionOpInner φ hφ hnc).toLinearMap) := by
  intro hinv
  let Λ : M →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (compositionOpInner φ hφ hnc x.1).diskFunction 0
      map_add' := fun x y ↦ by
        rw [Submodule.coe_add, map_add, HardySpace.diskFunction_add _ _ (by simp)]
      map_smul' := fun c x ↦ by
        rw [Submodule.coe_smul, map_smul, HardySpace.diskFunction_smul, RingHom.id_apply,
          smul_eq_mul] }
  have hnot_inj : ¬ Function.Injective Λ := fun hinj ↦ by
    have hle : Module.rank ℂ M ≤ 1 := by
      simpa only [CommSemiring.rank_self] using Λ.rank_le_of_injective hinj
    have h21 : (2 : Cardinal) ≤ 1 := hrank.trans hle
    norm_num at h21
  obtain ⟨x, hx0, hx_ne⟩ : ∃ x : M, Λ x = 0 ∧ x ≠ 0 := by
    by_contra! hall
    exact hnot_inj ((injective_iff_map_eq_zero Λ).mpr hall)
  set f : HardySpace := x.1
  have hfM : f ∈ M := x.2
  have hf_ne : f ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
  have hf0 : (compositionOpInner φ hφ hnc f).diskFunction 0 = 0 := hx0
  have hCφf_mem : compositionOpInner φ hφ hnc f ∈
      M.map (compositionOpInner φ hφ hnc).toLinearMap := ⟨f, hfM, rfl⟩
  obtain ⟨g, -, hg_eq⟩ := isNearlyBackwardShiftInvariant_iff.mp hinv
    (compositionOpInner φ hφ hnc f) hCφf_mem hf0
  have hshift_eq : compositionOpInner φ hφ hnc f =
      hardyShift (compositionOpInner φ hφ hnc g) := by
    have h := eq_smul_add_hardyShift (compositionOpInner φ hφ hnc f)
    rw [hf0, zero_smul, zero_add, ← hg_eq] at h
    exact h
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f.diskFunction ((toeplitz φ (hardyBasis 0)).diskFunction z) =
        z * g.diskFunction ((toeplitz φ (hardyBasis 0)).diskFunction z) := fun z hz ↦ by
    have h := congrArg (fun k : HardySpace ↦ k.diskFunction z) hshift_eq
    rwa [diskFunction_compositionOpInner φ hφ hnc f hz,
      diskFunction_hardyShift _ (mem_ball_zero_iff.mp hz),
      diskFunction_compositionOpInner φ hφ hnc g hz] at h
  have hae_zero : f.diskFunction =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] 0 := by
    filter_upwards [ae_exists_ne_diskFunction_eq_of_not_const_of_isInnerMultiplier
      hφ hnc hnbij] with ζ ⟨α, hα, β, hβ, hab, hFα, hFβ⟩
    have h1 : f.diskFunction ζ = α * g.diskFunction ζ := by
      simpa only [hFα] using hrel α hα
    have h2 : f.diskFunction ζ = β * g.diskFunction ζ := by
      simpa only [hFβ] using hrel β hβ
    have hsub : (α - β) * g.diskFunction ζ = 0 := by
      rw [sub_mul, ← h1, ← h2, sub_self]
    have hgζ : g.diskFunction ζ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)
    rw [Pi.zero_apply, h1, hgζ, mul_zero]
  have heqOn : EqOn f.diskFunction 0 (Metric.ball (0 : ℂ) 1) :=
    Measure.eqOn_open_of_ae_eq hae_zero isOpen_ball
      f.analyticOnNhd_diskFunction.continuousOn continuousOn_const
  exact hf_ne ((HardySpace.eqOn_diskFunction_zero_iff f).mp heqOn)

/-- For any nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$ that is not a disc
automorphism and any $F \in L^\infty(\mathbb{T})$ with
$2 \le \mathrm{rank}_{\mathbb{C}}(\ker T_F)$, the image $C_\varphi(\ker T_F)$ is not equal to any
Toeplitz kernel $\ker T_G$. -/
theorem map_compositionOpInner_ker_toeplitz_ne
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hnbij : ¬ BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hrank : 2 ≤ Module.rank ℂ (toeplitz F).ker)
    (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ((toeplitz F).ker).map (compositionOpInner φ hφ hnc).toLinearMap ≠ (toeplitz G).ker := by
  intro heq
  exact not_isNearlyBackwardShiftInvariant_map_compositionOpInner hrank hφ hnc hnbij
    (heq ▸ isNearlyBackwardShiftInvariant_ker_toeplitz G)

/-- For any nonconstant inner multiplier $\varphi \in H^\infty(\mathbb{T})$ that is not a disc
automorphism and any $\theta \in L^\infty(\mathbb{T})$ with
$2 \le \mathrm{rank}_{\mathbb{C}}\,K_\theta$, the image $C_\varphi(K_\theta)$ is not equal to any
model space $K_\eta$. -/
theorem map_compositionOpInner_modelSpace_ne
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hnbij : ¬ BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hrank : 2 ≤ Module.rank ℂ (modelSpace θ))
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (modelSpace θ).map (compositionOpInner φ hφ hnc).toLinearMap ≠ modelSpace η := by
  intro heq
  exact not_isNearlyBackwardShiftInvariant_map_compositionOpInner hrank hφ hnc hnbij
    (heq ▸ isNearlyBackwardShiftInvariant_modelSpace η)

end NonAutomorphicObstruction

/-! ### Disc-automorphism characterization of near $S^\dagger$-invariance -/

section AutomorphismCharacterization

private lemma isNearlyBackwardShiftInvariant_map_of_bijOn
    {M : Submodule ℂ HardySpace}
    (hM : ∀ ψ : LinfT, IsInnerMultiplier ψ → IsNearlyInvariant (toeplitz ψ) M)
    {φ : LinfT} (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hbij : BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsNearlyBackwardShiftInvariant (M.map (compositionOpInner φ hφ hnc).toLinearMap) := by
  let Φ := multiplierHInfty φ hφ.mem_hardyMultiplierAlgebra
  have hΦ_maps : MapsTo (Complex.bcfZeroExtend Φ.1)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hz, coe_multiplierHInfty_apply]
    exact hbij.mapsTo hz
  have hΦ_bij : BijOn (Complex.bcfZeroExtend Φ.1)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hbij.congr fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hz, coe_multiplierHInfty_apply]
  obtain ⟨u, a, hua⟩ :=
    (Complex.bijOn_ball_iff_exists_unitDiscStandardAutomorphismEquiv hΦ_maps).mp hΦ_bij
  let u₀ : Circle := (-1 : Circle) * u
  let a₀ : Metric.ball (0 : ℂ) 1 := ⟨(a : ℂ), mem_ball_zero_iff.mpr a.norm_lt_one⟩
  have heq_df : EqOn (toeplitz φ (hardyBasis 0)).diskFunction (diskAutomorphism u₀ a₀)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    let z : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    have hval : Φ.1 ⟨w, hw⟩ = (unitDiscStandardAutomorphismEquiv u a z : ℂ) := hua z
    rw [coe_multiplierHInfty_apply] at hval
    rw [hval, coe_unitDiscStandardAutomorphismEquiv_apply, diskAutomorphism_def]
    simp only [u₀, a₀, z, Complex.UnitDisc.coe_mk, Circle.coe_mul, Circle.coe_neg, Circle.coe_one]
    ring
  let C : HardySpace ≃L[ℂ] HardySpace :=
    ContinuousLinearEquiv.equivOfInverse
      (HardySpace.compositionOp (diskAutomorphism u₀ a₀)
        (differentiableOn_diskAutomorphism u₀ a₀) (mapsTo_ball_diskAutomorphism u₀ a₀))
      (HardySpace.compositionOp (diskAutomorphismInv u₀ a₀)
        (differentiableOn_diskAutomorphismInv u₀ a₀) (mapsTo_ball_diskAutomorphismInv u₀ a₀))
      (fun x ↦ ext_diskFunction fun z hz ↦ by
        rw [HardySpace.diskFunction_compositionOp _ _ _ hz,
          HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphismInv u₀ a₀ hz),
          diskAutomorphism_comp_inv u₀ a₀ (mem_ball_zero_iff.mp hz).le])
      (fun x ↦ ext_diskFunction fun z hz ↦ by
        rw [HardySpace.diskFunction_compositionOp _ _ _ hz,
          HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphism u₀ a₀ hz),
          diskAutomorphismInv_comp u₀ a₀ (mem_ball_zero_iff.mp hz).le])
  have hC_eq : compositionOpInner φ hφ hnc = C.toContinuousLinearMap := by
    rw [compositionOpInner_def]
    exact HardySpace.compositionOp_congr _ _ _ _ heq_df
  let u' : Circle := u₀⁻¹
  let a' : Metric.ball (0 : ℂ) 1 := ⟨(u₀ : ℂ) * a₀.1, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp a₀.2⟩
  have hpsi_inv : ∀ z : ℂ, diskAutomorphism u' a' z = diskAutomorphismInv u₀ a₀ z := fun z ↦ by
    rw [diskAutomorphism_def, diskAutomorphismInv_def]
    have hu' : (u' : ℂ) = starRingEnd ℂ (u₀ : ℂ) := Circle.coe_inv_eq_conj u₀
    have ha' : a'.1 = (u₀ : ℂ) * a₀.1 := rfl
    have hu1 : starRingEnd ℂ (u₀ : ℂ) * (u₀ : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; norm_num
    rw [hu', ha', map_mul]
    calc starRingEnd ℂ (u₀ : ℂ) * (((u₀ : ℂ) * a₀.1 - z) /
            (1 - starRingEnd ℂ (u₀ : ℂ) * starRingEnd ℂ a₀.1 * z))
        = (starRingEnd ℂ (u₀ : ℂ) * ((u₀ : ℂ) * a₀.1 - z)) /
            (1 - starRingEnd ℂ (u₀ : ℂ) * starRingEnd ℂ a₀.1 * z) := by ring
      _ = (a₀.1 - starRingEnd ℂ (u₀ : ℂ) * z) /
            (1 - starRingEnd ℂ a₀.1 * (starRingEnd ℂ (u₀ : ℂ) * z)) := by
            congr 1
            · linear_combination a₀.1 * hu1
            · ring
  have hconj : C.toContinuousLinearMap ∘L toeplitz (diskAutomorphismMultiplier u' a') ∘L
      C.symm.toContinuousLinearMap = hardyShift := by
    ext1 g
    refine ext_diskFunction fun z hz ↦ ?_
    have hψz : diskAutomorphism u₀ a₀ z ∈ Metric.ball (0 : ℂ) 1 :=
      mapsTo_ball_diskAutomorphism u₀ a₀ hz
    change (HardySpace.compositionOp (diskAutomorphism u₀ a₀) _ _
      (toeplitz (diskAutomorphismMultiplier u' a')
        (HardySpace.compositionOp (diskAutomorphismInv u₀ a₀) _ _ g))).diskFunction z =
      (hardyShift g).diskFunction z
    rw [HardySpace.diskFunction_compositionOp _ _ _ hz,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u' a').mem_hardyMultiplierAlgebra _
        (mem_ball_zero_iff.mp hψz),
      diskFunction_toeplitz_diskAutomorphismMultiplier u' a' hψz, hpsi_inv,
      HardySpace.diskFunction_compositionOp _ _ _ hψz,
      diskAutomorphismInv_comp u₀ a₀ (mem_ball_zero_iff.mp hz).le,
      diskFunction_hardyShift g (mem_ball_zero_iff.mp hz)]
  have hmap_eq : (compositionOpInner φ hφ hnc).toLinearMap = C.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hC_eq
  rw [hmap_eq, isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift]
  exact (isNearlyInvariant_map_iff_of_conj C hconj M).mp
    (hM _ (isInnerMultiplier_diskAutomorphismMultiplier u' a'))

/-- If $\varphi \in H^\infty(\mathbb{T})$ is a nonconstant inner multiplier whose disk function is a
holomorphic bijection of $B(0, 1)$, then $C_\varphi(\ker T_F)$ is nearly $S^\dagger$-invariant for
every $F \in L^\infty(\mathbb{T})$. -/
theorem isNearlyBackwardShiftInvariant_map_ker_toeplitz_of_bijOn
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hbij : BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsNearlyBackwardShiftInvariant
      (((toeplitz F).ker).map (compositionOpInner φ hφ hnc).toLinearMap) :=
  isNearlyBackwardShiftInvariant_map_of_bijOn
    (fun _ hψ ↦ isNearlyInvariant_toeplitz_ker_toeplitz hψ F) hφ hnc hbij

/-- If $\varphi \in H^\infty(\mathbb{T})$ is a nonconstant inner multiplier whose disk function is a
holomorphic bijection of $B(0, 1)$, then $C_\varphi(K_\theta)$ is nearly $S^\dagger$-invariant for
every $\theta \in L^\infty(\mathbb{T})$. -/
theorem isNearlyBackwardShiftInvariant_map_modelSpace_of_bijOn
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1)
    (hbij : BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsNearlyBackwardShiftInvariant
      ((modelSpace θ).map (compositionOpInner φ hφ hnc).toLinearMap) :=
  isNearlyBackwardShiftInvariant_map_of_bijOn
    (fun _ hψ ↦ isNearlyInvariant_toeplitz_modelSpace hψ θ) hφ hnc hbij

/-- Let $F \in L^\infty(\mathbb{T})$ satisfy $2 \le \mathrm{rank}_{\mathbb{C}}(\ker T_F)$, and let
$\varphi \in H^\infty(\mathbb{T})$ be a nonconstant inner multiplier. Then $C_\varphi(\ker T_F)$ is
nearly $S^\dagger$-invariant if and only if $F_{T_\varphi e_0}$ is a holomorphic bijection of
$B(0, 1)$ onto $B(0, 1)$. -/
theorem isNearlyBackwardShiftInvariant_map_ker_toeplitz_iff
    {F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hrank : 2 ≤ Module.rank ℂ (toeplitz F).ker)
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    IsNearlyBackwardShiftInvariant
        (((toeplitz F).ker).map (compositionOpInner φ hφ hnc).toLinearMap) ↔
      BijOn (toeplitz φ (hardyBasis 0)).diskFunction
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  ⟨fun hinv ↦ by_contra fun hnbij ↦
    not_isNearlyBackwardShiftInvariant_map_compositionOpInner hrank hφ hnc hnbij hinv,
    isNearlyBackwardShiftInvariant_map_ker_toeplitz_of_bijOn F hφ hnc⟩

/-- Let $\theta \in L^\infty(\mathbb{T})$ satisfy $2 \le \mathrm{rank}_{\mathbb{C}}\,K_\theta$, and
let $\varphi \in H^\infty(\mathbb{T})$ be a nonconstant inner multiplier. Then $C_\varphi(K_\theta)$
is nearly $S^\dagger$-invariant if and only if $F_{T_\varphi e_0}$ is a holomorphic bijection of
$B(0, 1)$ onto $B(0, 1)$. -/
theorem isNearlyBackwardShiftInvariant_map_modelSpace_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hrank : 2 ≤ Module.rank ℂ (modelSpace θ))
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1) :
    IsNearlyBackwardShiftInvariant
        ((modelSpace θ).map (compositionOpInner φ hφ hnc).toLinearMap) ↔
      BijOn (toeplitz φ (hardyBasis 0)).diskFunction
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  ⟨fun hinv ↦ by_contra fun hnbij ↦
    not_isNearlyBackwardShiftInvariant_map_compositionOpInner hrank hφ hnc hnbij hinv,
    isNearlyBackwardShiftInvariant_map_modelSpace_of_bijOn θ hφ hnc⟩

end AutomorphismCharacterization

/-! ### Positive, negative, and dimension-sharpness witnesses -/

section Witnesses

private lemma diskFunction_fourierLp_two {z : ℂ} :
    (toeplitz (fourierLp (T := 1) ∞ 2) (hardyBasis 0)).diskFunction z = z ^ 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, toeplitz_fourierLp_natCast_hardyBasis, add_zero,
    HardySpace.diskFunction_hardyBasis]

private lemma rank_modelSpace_fourierLp_natCast (n : ℕ) :
    Module.rank ℂ (modelSpace (fourierLp (T := 1) ∞ (n : ℤ))) = n := by
  have : Module.Finite ℂ (modelSpace (fourierLp (T := 1) ∞ (n : ℤ))) := by
    rw [modelSpace_fourierLp_natCast]
    exact Module.Finite.span_of_finite ℂ (Set.finite_range _)
  rw [← Module.finrank_eq_rank, finrank_modelSpace_fourierLp_natCast]

/-- The quadratic inner multiplier `fourierLp (T := 1) ∞ 2` ($z \mapsto z^2$) is a nonconstant
inner multiplier whose disk function is not a bijection of $B(0, 1)$. -/
theorem isInnerMultiplier_and_not_bijOn_fourierLp_two :
    IsInnerMultiplier (fourierLp (T := 1) ∞ 2) ∧
      (∀ u : Circle, fourierLp (T := 1) ∞ 2 ≠ (u : ℂ) • 1) ∧
      ¬ BijOn (toeplitz (fourierLp (T := 1) ∞ 2) (hardyBasis 0)).diskFunction
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hφ : IsInnerMultiplier (fourierLp (T := 1) ∞ 2) :=
    isInnerMultiplier_fourierLp_natCast 2
  have hmaps : MapsTo (toeplitz (fourierLp (T := 1) ∞ 2) (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, diskFunction_fourierLp_two, norm_pow]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  refine ⟨hφ, (mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mp hmaps, fun hbij ↦ ?_⟩
  have h1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have h2 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have heq : (toeplitz (fourierLp (T := 1) ∞ 2) (hardyBasis 0)).diskFunction (1 / 2 : ℂ) =
      (toeplitz (fourierLp (T := 1) ∞ 2) (hardyBasis 0)).diskFunction (-1 / 2 : ℂ) := by
    rw [diskFunction_fourierLp_two, diskFunction_fourierLp_two]; ring
  have hinj := hbij.injOn h1 h2 heq
  norm_num at hinj

/-- Concrete non-automorphism witness at dimension $2$: under $\varphi = e_2$ ($z \mapsto z^2$),
the image of the $2$-dimensional model space $K_{e_2} = \mathrm{span}\{e_0, e_1\}$ has rank $2$
and is not nearly $S^\dagger$-invariant. -/
theorem not_isNearlyBackwardShiftInvariant_map_fourierLp_two_modelSpace_two :
    let h := isInnerMultiplier_and_not_bijOn_fourierLp_two
    Module.rank ℂ (modelSpace (fourierLp (T := 1) ∞ 2)) = 2 ∧
      ¬ IsNearlyBackwardShiftInvariant
        ((modelSpace (fourierLp (T := 1) ∞ 2)).map
          (compositionOpInner (fourierLp (T := 1) ∞ 2) h.1 h.2.1).toLinearMap) := by
  dsimp only
  have hrank : Module.rank ℂ (modelSpace (fourierLp (T := 1) ∞ 2)) = 2 :=
    rank_modelSpace_fourierLp_natCast 2
  refine ⟨hrank, not_isNearlyBackwardShiftInvariant_map_compositionOpInner
    (hrank.symm ▸ le_rfl) _ _ isInnerMultiplier_and_not_bijOn_fourierLp_two.2.2⟩

/-- Sharpness of the hypothesis $2 \le \mathrm{rank}_{\mathbb{C}}\,M$ at dimension $1$: under the
non-automorphic inner multiplier $\varphi = e_2$ ($z \mapsto z^2$), the $1$-dimensional model
space $K_{e_1} = \mathbb{C} \cdot e_0$ satisfies $C_{e_2}(K_{e_1}) = K_{e_1}$, which is nearly
$S^\dagger$-invariant. -/
theorem map_fourierLp_two_modelSpace_one_eq_and_isNearlyBackwardShiftInvariant :
    let h := isInnerMultiplier_and_not_bijOn_fourierLp_two
    Module.rank ℂ (modelSpace (fourierLp (T := 1) ∞ 1)) = 1 ∧
      (modelSpace (fourierLp (T := 1) ∞ 1)).map
          (compositionOpInner (fourierLp (T := 1) ∞ 2) h.1 h.2.1).toLinearMap =
        modelSpace (fourierLp (T := 1) ∞ 1) ∧
      IsNearlyBackwardShiftInvariant
        ((modelSpace (fourierLp (T := 1) ∞ 1)).map
          (compositionOpInner (fourierLp (T := 1) ∞ 2) h.1 h.2.1).toLinearMap) := by
  dsimp only
  have hrank : Module.rank ℂ (modelSpace (fourierLp (T := 1) ∞ 1)) = 1 :=
    rank_modelSpace_fourierLp_natCast 1
  have hspan : modelSpace (fourierLp (T := 1) ∞ 1) = Submodule.span ℂ {hardyBasis 0} := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, modelSpace_fourierLp_natCast 1]
    congr 1
    ext x
    simp
  have hmap : (modelSpace (fourierLp (T := 1) ∞ 1)).map
      (compositionOpInner (fourierLp (T := 1) ∞ 2)
        isInnerMultiplier_and_not_bijOn_fourierLp_two.1
        isInnerMultiplier_and_not_bijOn_fourierLp_two.2.1).toLinearMap =
      modelSpace (fourierLp (T := 1) ∞ 1) := by
    rw [hspan, Submodule.map_span, Set.image_singleton, ContinuousLinearMap.coe_coe,
      compositionOpInner_hardyBasis_zero]
  refine ⟨hrank, hmap, hmap.symm ▸ isNearlyBackwardShiftInvariant_modelSpace _⟩

/-- Positive non-identity automorphism witness at dimension $2$: for the Möbius automorphism
$\psi_{1, 1/2}(z) = (1/2 - z)/(1 - z/2)$ (with $\psi_{1, 1/2}(0) = 1/2 \ne 0$), the image of the
$2$-dimensional model space $K_{e_2}$ under $C_{\psi_{1, 1/2}}$ is nearly $S^\dagger$-invariant. -/
theorem isNearlyBackwardShiftInvariant_map_diskAutomorphismMultiplier_modelSpace_two :
    ∃ (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
      (hφ : IsInnerMultiplier φ) (hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1),
      (toeplitz φ (hardyBasis 0)).diskFunction 0 ≠ 0 ∧
      BijOn (toeplitz φ (hardyBasis 0)).diskFunction
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      IsNearlyBackwardShiftInvariant
        ((modelSpace (fourierLp (T := 1) ∞ 2)).map
          (compositionOpInner φ hφ hnc).toLinearMap) := by
  let a : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let φ := diskAutomorphismMultiplier 1 a
  have hφ : IsInnerMultiplier φ := isInnerMultiplier_diskAutomorphismMultiplier 1 a
  have hmaps : MapsTo (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 a hz]
    exact mapsTo_ball_diskAutomorphism 1 a hz
  have hnc : ∀ u : Circle, φ ≠ (u : ℂ) • 1 :=
    (mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier hφ).mp hmaps
  have hbij : BijOn (toeplitz φ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    refine ⟨hmaps, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 a hz₁,
        diskFunction_toeplitz_diskAutomorphismMultiplier 1 a hz₂] at hfeq
      have h := congrArg (diskAutomorphismInv 1 a) hfeq
      rwa [diskAutomorphismInv_comp 1 a (mem_ball_zero_iff.mp hz₁).le,
        diskAutomorphismInv_comp 1 a (mem_ball_zero_iff.mp hz₂).le] at h
    · refine ⟨diskAutomorphismInv 1 a w, mapsTo_ball_diskAutomorphismInv 1 a hw, ?_⟩
      rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 a
          (mapsTo_ball_diskAutomorphismInv 1 a hw),
        diskAutomorphism_comp_inv 1 a (mem_ball_zero_iff.mp hw).le]
  have h0 : (toeplitz φ (hardyBasis 0)).diskFunction 0 ≠ 0 := by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 a (mem_ball_self zero_lt_one),
      diskAutomorphism_apply_zero]
    simp [a]
  exact ⟨φ, hφ, hnc, h0, hbij,
    isNearlyBackwardShiftInvariant_map_modelSpace_of_bijOn _ hφ hnc hbij⟩

end Witnesses

end Papers.arxiv_2309_08306

end
