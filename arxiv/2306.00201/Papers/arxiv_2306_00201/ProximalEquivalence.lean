module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2306.00201/README.md.
-/

public import Papers.arxiv_2306_00201.GeneralizedImplicitFTRL

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# First-Order Optimality and Proximal Equivalence with Implicit OMD

Formalization of Subsection 3.1 (`\label{sec:prox}`,
`mainresult.tex`) of Keyi Chen and Francesco Orabona,
*Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`), characterizing the
exact and inexact surrogate minimizers of `H_t` and `H'_t` via subdifferentials and bridging
quadratic-regularized Generalized Implicit FTRL updates to canonical
`TauCeti.moreauYosidaResolvent` and `TauCeti.proximalMap` updates of Implicit Online Mirror
Descent.

## Main declarations

- **First-order optimality conditions (`\label{eq:cond_update_exact}`,
  `\label{eq:cond_update_inexact}`)**:
  - `Papers.«arxiv-2306.00201».convexOn_restrictedConj`,
    `Papers.«arxiv-2306.00201».hasGradientAt_restrictedConj_of_isMinOn`: convexity and envelope
    differentiability of `restrictedConj ψ V`.
  - `Papers.«arxiv-2306.00201».isMin_H_iff_mem_subdifferential_conj`,
    `Papers.«arxiv-2306.00201».mem_subdifferential_lossConj_iff`,
    `Papers.«arxiv-2306.00201».isMin_H_iff_mem_subdifferential_next`,
    `Papers.«arxiv-2306.00201».isMin_H_tfae`: first-order optimality and three-way `List.TFAE`
    characterization for minimizing `z ↦ h (θ - z) + ℓ^\star(z)`.
  - `Papers.«arxiv-2306.00201».isMin_restrictedConj_H_iff_mem_subdifferential_next`,
    `Papers.«arxiv-2306.00201».isMin_restrictedConj_HPrime_iff_mem_subdifferential`,
    `Papers.«arxiv-2306.00201».isMin_giftrlHEReal_iff_mem_subdifferential_next`,
    `Papers.«arxiv-2306.00201».isMin_giftrlHPrimeEReal_iff_mem_subdifferential`: exact and inexact
    first-order optimality equivalences for `restrictedConj` and `giftrlHEReal` /
    `giftrlHPrimeEReal`.
- **Euclidean proximal operator & canonical Moreau–Yosida bridge**:
  - `Papers.«arxiv-2306.00201».euclideanProxObj`, `Papers.«arxiv-2306.00201».euclideanProxSet`,
    `Papers.«arxiv-2306.00201».mem_euclideanProxSet_iff_mem_subdifferential`,
    `Papers.«arxiv-2306.00201».subsingleton_euclideanProxSet`,
    `Papers.«arxiv-2306.00201».mem_euclideanProxSet_iff_eq_sub_smul_gradient`.
  - `Papers.«arxiv-2306.00201».euclideanProxSet_eq_moreauYosidaResolvent`,
    `Papers.«arxiv-2306.00201».mem_euclideanProxSet_iff_eq_proximalMap`: identification of
    `euclideanProxSet` with `TauCeti.moreauYosidaResolvent` and `TauCeti.proximalMap`.
- **Quadratic regularizers & Implicit OMD reduction (`\label{eq:prox_ftrl_2}`,
  `\label{eq:prox_ftrl_1}`, `\label{eq:prox_omd}`)**:
  - `Papers.«arxiv-2306.00201».quadRegularizer`,
    `Papers.«arxiv-2306.00201».isMinOn_giftrlObj_quadRegularizer_iff`,
    `Papers.«arxiv-2306.00201».fenchelConjugate_quadRegularizer`,
    `Papers.«arxiv-2306.00201».restrictedConj_quadRegularizer_univ`.
  - `Papers.«arxiv-2306.00201».quadRegularizer_exact_update_iff_mem_euclideanProxSet_theta`,
    `Papers.«arxiv-2306.00201».quadRegularizer_exact_update_iff_mem_euclideanProxSet`,
    `Papers.«arxiv-2306.00201».quadRegularizer_inexact_update_iff_mem_euclideanProxSet`,
    `Papers.«arxiv-2306.00201».quadRegularizer_inexact_update_eq_smul`,
    `Papers.«arxiv-2306.00201».quadRegularizer_updates_eq_implicitOMD_of_lambda_eq`,
    `Papers.«arxiv-2306.00201».quadRegularizer_exact_update_eq_proximalMap`,
    `Papers.«arxiv-2306.00201».quadRegularizer_inexact_update_eq_smul_proximalMap`,
    `Papers.«arxiv-2306.00201».quadRegularizer_updates_eq_proximalMap_of_lambda_eq`,
    `Papers.«arxiv-2306.00201».proximal_equivalence_concrete_witness`.

## Source correspondence

Read against `mainresult.tex` (`\label{sec:prox}`, Subsection 3.1):
- `\label{eq:cond_update_exact}`, `\label{eq:cond_update_inexact}` (lines 142–158):
  `isMin_H_iff_mem_subdifferential_conj`, `mem_subdifferential_lossConj_iff`,
  `isMin_H_iff_mem_subdifferential_next`, `isMin_H_tfae`, `convexOn_restrictedConj`,
  `hasGradientAt_restrictedConj_of_isMinOn`,
  `isMin_restrictedConj_H_iff_mem_subdifferential_next`,
  `isMin_restrictedConj_HPrime_iff_mem_subdifferential`,
  `isMin_giftrlHEReal_iff_mem_subdifferential_next`,
  `isMin_giftrlHPrimeEReal_iff_mem_subdifferential`.
- Euclidean proximal definition and properties (lines 162–169):
  `euclideanProxObj`, `euclideanProxSet`, `mem_euclideanProxSet_iff_mem_subdifferential`,
  `subsingleton_euclideanProxSet`, `mem_euclideanProxSet_iff_eq_sub_smul_gradient`,
  `euclideanProxSet_eq_moreauYosidaResolvent`, `mem_euclideanProxSet_iff_eq_proximalMap`.
- `\label{eq:prox_ftrl_2}`, `\label{eq:prox_ftrl_1}`, `\label{eq:prox_omd}` (lines 170–206):
  `quadRegularizer`, `isMinOn_giftrlObj_quadRegularizer_iff`, `fenchelConjugate_quadRegularizer`,
  `restrictedConj_quadRegularizer_univ`,
  `quadRegularizer_exact_update_iff_mem_euclideanProxSet_theta`,
  `quadRegularizer_exact_update_iff_mem_euclideanProxSet`,
  `quadRegularizer_inexact_update_iff_mem_euclideanProxSet`,
  `quadRegularizer_inexact_update_eq_smul`,
  `quadRegularizer_updates_eq_implicitOMD_of_lambda_eq`,
  `quadRegularizer_exact_update_eq_proximalMap`,
  `quadRegularizer_inexact_update_eq_smul_proximalMap`,
  `quadRegularizer_updates_eq_proximalMap_of_lambda_eq`,
  `proximal_equivalence_concrete_witness`.

## Source correspondence notes

See `Papers/arxiv-2306.00201/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2306.00201/GeneralizedImplicitFTRL.lean`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient NNReal

namespace Papers.arxiv_2306_00201

/-! ### First-order optimality conditions for `H_t` and `H'_t` -/

section Optimality

section LossEpigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_epigraph_coe_loss {ℓ : E → ℝ} (hℓ : ConvexOn ℝ Set.univ ℓ) :
    Convex ℝ {p : E × ℝ | (ℓ p.1 : EReal) ≤ p.2} := by
  classical simpa only [Set.mem_univ, ite_true] using
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hℓ

/-- When `V` is nonempty and `ψ_V^\star` never takes the value `⊤`, `restrictedConj ψ V` is
convex on `Set.univ`. -/
theorem convexOn_restrictedConj {ψ : E → ℝ} {V : Set E} (hV : V.Nonempty)
    (hfin : ∀ θ : E, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≠ ⊤) :
    ConvexOn ℝ Set.univ (restrictedConj ψ V) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hbot : ∀ θ : E, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (by rw [restrictToSet_of_mem ψ hx₀]; exact EReal.coe_ne_top _)
  have hdom : {θ | TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≠ ⊤} = Set.univ :=
    Set.eq_univ_iff_forall.2 hfin
  have hr : (fun θ ↦ (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ).toReal) =
      restrictedConj ψ V := rfl
  have hconv := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (restrictToSet ψ V)) hbot
  rwa [hdom, hr] at hconv

end LossEpigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma fenchelConjugate_loss_biconjugate {ℓ : E → ℝ}
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    TauCeti.fenchelConjugate (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) =
      fun w ↦ (ℓ w : EReal) :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_coe_loss hℓ_conv)
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hℓ_lsc EReal.coe_strictMono.monotone)
    fun _ ↦ EReal.coe_ne_bot _

private lemma exists_fenchelConjugate_loss_ne_top {ℓ : E → ℝ}
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    ∃ z₀ : E, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z₀ ≠ ⊤ := by
  by_contra htop
  push Not at htop
  have hbiconj := congr_fun (fenchelConjugate_loss_biconjugate hℓ_conv hℓ_lsc) 0
  have hbot :
      TauCeti.fenchelConjugate (innerₗ E)
          (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) 0 = ⊥ :=
    (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ E)).2 htop
  rw [hbot] at hbiconj
  exact EReal.coe_ne_bot _ hbiconj.symm

/-- First-order optimality equivalence for minimizing `z ↦ h (θ - z) + ℓ^\star(z)` in terms of
the subdifferential of `ℓ^\star`, for a convex function `h` with gradient `x_next` at `θ - z_t` and
a closed convex loss `ℓ`. -/
theorem isMin_H_iff_mem_subdifferential_conj {h ℓ : E → ℝ} {θ z_t x_next : E}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_grad : HasGradientAt h x_next (θ - z_t))
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    IsMinOn (fun z ↦ (h (θ - z) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z) Set.univ z_t ↔
      x_next ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) z_t := by
  set ℓStar : E → EReal := TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))
  have hbot : ∀ z, ℓStar z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) z
  have hepi : Convex ℝ {p : E × ℝ | ℓStar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) _
  constructor
  · intro hmin
    obtain ⟨z₀, hz₀⟩ := exists_fenchelConjugate_loss_ne_top hℓ_conv hℓ_lsc
    change ℓStar z₀ ≠ ⊤ at hz₀
    have hle_z₀ : (h (θ - z_t) : EReal) + ℓStar z_t ≤ (h (θ - z₀) : EReal) + ℓStar z₀ :=
      hmin (Set.mem_univ z₀)
    have hfin_zt : ℓStar z_t ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_add_top, ← EReal.coe_toReal hz₀ (hbot z₀), ← EReal.coe_add,
        top_le_iff] at hle_z₀
      exact EReal.coe_ne_top _ hle_z₀
    have hu_conv : ConvexOn ℝ {z | ℓStar z ≠ ⊤} (fun z ↦ (ℓStar z).toReal) :=
      TauCeti.convexOn_toReal hepi hbot
    have hg_fderiv : HasFDerivAt (fun z ↦ -h (θ - z)) (innerSL ℝ x_next) z_t := by
      have haff : HasFDerivAt (fun z : E ↦ θ - z) (-ContinuousLinearMap.id ℝ E) z_t := by
        rw [← zero_sub (ContinuousLinearMap.id ℝ E)]
        exact (hasFDerivAt_const (𝕜 := ℝ) θ z_t).sub (hasFDerivAt_id (𝕜 := ℝ) z_t)
      have hcomp := (hh_grad.hasFDerivAt.comp z_t haff).neg
      have hder :
          -((InnerProductSpace.toDual ℝ E x_next).comp (-ContinuousLinearMap.id ℝ E)) =
            innerSL ℝ x_next := by
        ext v
        rw [neg_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
          InnerProductSpace.toDual_apply_apply, inner_neg_right, neg_neg, innerSL_apply_apply]
      rwa [hder] at hcomp
    have hlocal : IsLocalMinOn (fun z ↦ (ℓStar z).toReal - (-h (θ - z))) {z | ℓStar z ≠ ⊤} z_t :=
      eventually_nhdsWithin_of_forall fun z hz ↦ by
        have hle : (h (θ - z_t) : EReal) + ℓStar z_t ≤ (h (θ - z) : EReal) + ℓStar z :=
          hmin (Set.mem_univ z)
        rw [← EReal.coe_toReal hfin_zt (hbot z_t), ← EReal.coe_toReal hz (hbot z),
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        dsimp only
        linarith
    have htan := hu_conv.add_le_of_isLocalMinOn_sub hfin_zt hg_fderiv.hasFDerivWithinAt hlocal
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hfin_zt).2
      fun z hz ↦ ?_
    have htz := htan z hz
    rw [innerSL_apply_apply] at htz
    rw [innerₗ_apply_apply, real_inner_comm]
    exact htz
  · intro hx_next z _
    have hfin_zt : ℓStar z_t ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hx_next
    rw [Set.mem_ofPred_eq]
    dsimp only
    rcases eq_or_ne (ℓStar z) ⊤ with hz | hz
    · rw [hz, EReal.coe_add_top]
      exact le_top
    · have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hx_next hz
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      have htan := hh_conv.inner_gradient_sub_le hh_grad.differentiableAt (θ - z)
      rw [hh_grad.gradient, show (θ - z) - (θ - z_t) = -(z - z_t) by abel,
        inner_neg_right] at htan
      rw [← EReal.coe_toReal hfin_zt (hbot z_t), ← EReal.coe_toReal hz (hbot z),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Conjugate-subgradient reciprocity for a closed convex real-valued loss `ℓ`:
`x_next ∈ ∂ℓ^\star(z_t) ↔ z_t ∈ ∂ℓ(x_next)`. -/
theorem mem_subdifferential_lossConj_iff {ℓ : E → ℝ} {z_t x_next : E}
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    x_next ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) z_t ↔
      z_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_next := by
  have hbiconj := congr_fun (fenchelConjugate_loss_biconjugate hℓ_conv hℓ_lsc) x_next
  conv_lhs at hbiconj => arg 1; rw [← flip_innerₗ]
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) (y := z_t) hbiconj

/-- First-order optimality equivalence for minimizing `z ↦ h (θ - z) + ℓ^\star(z)`:
`z_t` is a global minimizer iff `z_t ∈ ∂ℓ(x_next)`, where `x_next` is the gradient of the convex
function `h` at `θ - z_t`. -/
theorem isMin_H_iff_mem_subdifferential_next {h ℓ : E → ℝ} {θ z_t x_next : E}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_grad : HasGradientAt h x_next (θ - z_t))
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    IsMinOn (fun z ↦ (h (θ - z) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z) Set.univ z_t ↔
      z_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_next :=
  (isMin_H_iff_mem_subdifferential_conj hh_conv hh_grad hℓ_conv hℓ_lsc).trans
    (mem_subdifferential_lossConj_iff hℓ_conv hℓ_lsc)

/-- Three-way `List.TFAE` optimality equivalence linking minimization of
`z ↦ h (θ - z) + ℓ^\star(z)`, `x_next ∈ ∂ℓ^\star(z_t)`, and `z_t ∈ ∂ℓ(x_next)`. -/
theorem isMin_H_tfae {h ℓ : E → ℝ} {θ z_t x_next : E}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_grad : HasGradientAt h x_next (θ - z_t))
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_lsc : LowerSemicontinuous ℓ) :
    List.TFAE [
      IsMinOn (fun z ↦ (h (θ - z) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z) Set.univ z_t,
      x_next ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) z_t,
      z_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_next
    ] := by
  tfae_have 1 ↔ 2 := isMin_H_iff_mem_subdifferential_conj hh_conv hh_grad hℓ_conv hℓ_lsc
  tfae_have 2 ↔ 3 := mem_subdifferential_lossConj_iff hℓ_conv hℓ_lsc
  tfae_finish

/-- If `x ∈ V` minimizes `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V`, `ψ_V^\star` is finite near `θ`, and
`restrictedConj ψ V` is differentiable at `θ`, then `restrictedConj ψ V` has gradient `x` at `θ`. -/
theorem hasGradientAt_restrictedConj_of_isMinOn {ψ : E → ℝ} {V : Set E} {θ x : E}
    (hx : x ∈ V) (hmin : IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x)
    (hdom : ∀ᶠ θ' in 𝓝 θ, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ' ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (restrictedConj ψ V) θ) :
    HasGradientAt (restrictedConj ψ V) x θ := by
  have hsum : restrictToSet ψ V x +
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ = (innerₗ E x θ : EReal) := by
    rw [restrictToSet_of_mem ψ hx, fenchelConjugate_restrictToSet_eq_neg_of_isMinOn hx hmin,
      ← EReal.coe_add, innerₗ_apply_apply, real_inner_comm]
    congr 1
    ring
  have hsub_x : θ ∈ TauCeti.subdifferential (innerₗ E) (restrictToSet ψ V) x :=
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).2 hsum
  have hsub_θ : x ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V)) θ := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hsub_x
  have hr : (fun θ' ↦ (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ').toReal) =
      restrictedConj ψ V := rfl
  have hgrad := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hsub_θ hdom
    (by rwa [hr])
  rwa [hr] at hgrad

/-- Exact update optimality condition for `restrictedConj`: when `V` is nonempty,
`ψ_{t+1,V}^\star` is everywhere finite, `x_{t+1} ∈ V` minimizes `F_{t+1}` on `V`,
`restrictedConj (ψ (t + 1)) V` is differentiable at `θ_t - z_t`, and `ℓ_t` is closed and convex,
minimizing `w ↦ restrictedConj (ψ (t + 1)) V (θ_t - w) + ℓ_t^\star(w)` at `z_t` is equivalent to
`z_t ∈ ∂ℓ_t(x_{t+1})`. -/
theorem isMin_restrictedConj_H_iff_mem_subdifferential_next {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ} (hV : V.Nonempty)
    (hψ_fin : ∀ θ' : E,
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) θ' ≠ ⊤)
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1)))
    (hdiff : DifferentiableAt ℝ (restrictedConj (ψ (t + 1)) V) (giftrlTheta z t - z t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ t u : EReal)) w) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal)) (x (t + 1)) := by
  have hconv := convexOn_restrictedConj hV hψ_fin
  have hmin' : IsMinOn (fun w ↦ ψ (t + 1) w - ⟪giftrlTheta z t - z t, w⟫_ℝ) V (x (t + 1)) := by
    intro w hw
    have hle := hmin_next hw
    rw [Set.mem_ofPred_eq] at hle ⊢
    dsimp only at hle ⊢
    rw [giftrlObj_eq_sub_inner_giftrlTheta, giftrlObj_eq_sub_inner_giftrlTheta,
      giftrlTheta_succ] at hle
    exact hle
  have hgrad := hasGradientAt_restrictedConj_of_isMinOn hx_next hmin'
    (Eventually.of_forall hψ_fin) hdiff
  exact isMin_H_iff_mem_subdifferential_next hconv hgrad hℓ_conv hℓ_lsc

/-- Inexact update optimality condition for `restrictedConj`: when `V` is nonempty,
`ψ_{t,V}^\star` is everywhere finite, `restrictedConj (ψ t) V` is differentiable at `θ_t - z_t`,
and `ℓ_t` is closed and convex, minimizing
`w ↦ restrictedConj (ψ t) V (θ_t - w) + ℓ_t^\star(w)` at `z_t` is equivalent to
`z_t ∈ ∂ℓ_t(∇ ψ_{t,V}^\star(θ_{t+1}))`. -/
theorem isMin_restrictedConj_HPrime_iff_mem_subdifferential {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z : ℕ → E} {t : ℕ} (hV : V.Nonempty)
    (hψ_fin : ∀ θ' : E, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) θ' ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (restrictedConj (ψ t) V) (giftrlTheta z t - z t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (fun w ↦ (restrictedConj (ψ t) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ t u : EReal)) w) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal))
        (gradient (restrictedConj (ψ t) V) (giftrlTheta z (t + 1))) := by
  have hconv := convexOn_restrictedConj hV hψ_fin
  rw [giftrlTheta_succ]
  exact isMin_H_iff_mem_subdifferential_next hconv hdiff.hasGradientAt hℓ_conv hℓ_lsc

/-- Exact update first-order optimality condition (`\label{eq:cond_update_exact}`) directly for the
extended-real surrogate objective `giftrlHEReal`: `z_t` minimizes `H_t` on `E` iff
`z_t ∈ ∂ℓ_t(x_{t+1})`. -/
theorem isMin_giftrlHEReal_iff_mem_subdifferential_next {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ} (hV : V.Nonempty)
    (hψ_fin : ∀ θ' : E,
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) θ' ≠ ⊤)
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1)))
    (hdiff : DifferentiableAt ℝ (restrictedConj (ψ (t + 1)) V) (giftrlTheta z t - z t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal)) (x (t + 1)) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hfun : giftrlHEReal ψ V ℓ z t =
      fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ t u : EReal)) w := by
    ext w
    have hbot :
        TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
          (giftrlTheta z t - w) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E)
        (by rw [restrictToSet_of_mem _ hx₀]; exact EReal.coe_ne_top _) _
    rw [giftrlHEReal_def, restrictedConj_def,
      EReal.coe_toReal (hψ_fin (giftrlTheta z t - w)) hbot]
  rw [hfun]
  exact isMin_restrictedConj_H_iff_mem_subdifferential_next ⟨x₀, hx₀⟩ hψ_fin hx_next hmin_next
    hdiff hℓ_conv hℓ_lsc

/-- Inexact update first-order optimality condition (`\label{eq:cond_update_inexact}`) directly for
the extended-real surrogate objective `giftrlHPrimeEReal`: `z_t` minimizes `H'_t` on `E` iff
`z_t ∈ ∂ℓ_t(∇ ψ_{t,V}^\star(θ_{t+1}))`. -/
theorem isMin_giftrlHPrimeEReal_iff_mem_subdifferential {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z : ℕ → E} {t : ℕ} (hV : V.Nonempty)
    (hψ_fin : ∀ θ' : E, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) θ' ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (restrictedConj (ψ t) V) (giftrlTheta z t - z t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (giftrlHPrimeEReal ψ V ℓ z t) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal))
        (gradient (restrictedConj (ψ t) V) (giftrlTheta z (t + 1))) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hfun : giftrlHPrimeEReal ψ V ℓ z t =
      fun w ↦ (restrictedConj (ψ t) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ t u : EReal)) w := by
    ext w
    have hbot :
        TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V)
          (giftrlTheta z t - w) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E)
        (by rw [restrictToSet_of_mem _ hx₀]; exact EReal.coe_ne_top _) _
    rw [giftrlHPrimeEReal_def, restrictedConj_def,
      EReal.coe_toReal (hψ_fin (giftrlTheta z t - w)) hbot]
  rw [hfun]
  exact isMin_restrictedConj_HPrime_iff_mem_subdifferential ⟨x₀, hx₀⟩ hψ_fin hdiff hℓ_conv hℓ_lsc

end Optimality

/-! ### Euclidean proximal operators and Moreau–Yosida resolvent bridge -/

section ProximalNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Euclidean proximal objective `x ↦ (1 / 2) * ‖x - y‖ ^ 2 + η * f x`. -/
@[expose] def euclideanProxObj (η : ℝ) (f : E → ℝ) (y x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + η * f x

/-- Defining formula of `Papers.«arxiv-2306.00201».euclideanProxObj`. -/
theorem euclideanProxObj_def (η : ℝ) (f : E → ℝ) (y x : E) :
    euclideanProxObj η f y x = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + η * f x :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».euclideanProxObj`. -/
@[simp, grind =]
theorem euclideanProxObj_apply (η : ℝ) (f : E → ℝ) (y x : E) :
    euclideanProxObj η f y x = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + η * f x :=
  rfl

/-- Set of global minimizers of `Papers.«arxiv-2306.00201».euclideanProxObj η f y` on `E`. -/
@[expose] def euclideanProxSet (η : ℝ) (f : E → ℝ) (y : E) : Set E :=
  {p : E | IsMinOn (euclideanProxObj η f y) Set.univ p}

/-- Defining formula of `Papers.«arxiv-2306.00201».euclideanProxSet`. -/
theorem euclideanProxSet_def (η : ℝ) (f : E → ℝ) (y : E) :
    euclideanProxSet η f y = {p : E | IsMinOn (euclideanProxObj η f y) Set.univ p} :=
  rfl

/-- Membership characterization of `Papers.«arxiv-2306.00201».euclideanProxSet`. -/
@[simp, grind =]
theorem mem_euclideanProxSet_iff_isMinOn {η : ℝ} {f : E → ℝ} {y p : E} :
    p ∈ euclideanProxSet η f y ↔ IsMinOn (euclideanProxObj η f y) Set.univ p :=
  Iff.rfl

/-- Quadratic regularizer `ψ_λ(x) = (λ / 2) * ‖x‖ ^ 2`. -/
@[expose] def quadRegularizer (lam : ℝ) (x : E) : ℝ :=
  (lam / 2) * ‖x‖ ^ 2

/-- Defining formula of `Papers.«arxiv-2306.00201».quadRegularizer`. -/
theorem quadRegularizer_def (lam : ℝ) (x : E) :
    quadRegularizer lam x = (lam / 2) * ‖x‖ ^ 2 :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».quadRegularizer`. -/
@[simp, grind =]
theorem quadRegularizer_apply (lam : ℝ) (x : E) :
    quadRegularizer lam x = (lam / 2) * ‖x‖ ^ 2 :=
  rfl

/-- Identification of `Papers.«arxiv-2306.00201».euclideanProxSet` with the canonical
`TauCeti.moreauYosidaResolvent` for `0 < η`. -/
theorem euclideanProxSet_eq_moreauYosidaResolvent {η : NNReal} (hη : 0 < η) (f : E → ℝ) (y : E) :
    euclideanProxSet (η : ℝ) f y = TauCeti.moreauYosidaResolvent (fun w ↦ (f w : EReal)) η y := by
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  ext p
  rw [mem_euclideanProxSet_iff_isMinOn, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    euclideanProxObj_def, euclideanProxObj_def, norm_sub_rev y p, norm_sub_rev y w]
  constructor
  · intro hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hη'.le)
    have h1 : (η : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖p - y‖ ^ 2 + (η : ℝ) * f p) =
        f p + ‖p - y‖ ^ 2 / (2 * (η : ℝ)) := by
      field_simp [hη'.ne']
      ring
    have h2 : (η : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖w - y‖ ^ 2 + (η : ℝ) * f w) =
        f w + ‖w - y‖ ^ 2 / (2 * (η : ℝ)) := by
      field_simp [hη'.ne']
      ring
    linarith
  · intro hle
    have hmul := mul_le_mul_of_nonneg_left hle hη'.le
    have h1 : (η : ℝ) * (f p + ‖p - y‖ ^ 2 / (2 * (η : ℝ))) =
        (1 / 2 : ℝ) * ‖p - y‖ ^ 2 + (η : ℝ) * f p := by
      field_simp [hη'.ne']
      ring
    have h2 : (η : ℝ) * (f w + ‖w - y‖ ^ 2 / (2 * (η : ℝ))) =
        (1 / 2 : ℝ) * ‖w - y‖ ^ 2 + (η : ℝ) * f w := by
      field_simp [hη'.ne']
      ring
    linarith

end ProximalNormed

section Proximal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a Hilbert space, for closed convex `f` and `0 < η`, membership in `euclideanProxSet`
coincides with equality with the canonical single-valued `TauCeti.proximalMap`. -/
theorem mem_euclideanProxSet_iff_eq_proximalMap [CompleteSpace E] {η : NNReal} (hη : 0 < η)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) {y p : E} :
    p ∈ euclideanProxSet (η : ℝ) f y ↔ p = TauCeti.proximalMap (fun w ↦ (f w : EReal)) η y := by
  have : Nonempty E := ⟨y⟩
  have hepi : Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ q.2} := by
    classical simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hf_conv
  rw [euclideanProxSet_eq_moreauYosidaResolvent hη f y,
    ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe f) hepi
      (continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc EReal.coe_strictMono.monotone) hη]

/-- Subdifferential characterization of the Euclidean proximal operator: for convex `f` and `η > 0`,
`p ∈ euclideanProxSet η f y ↔ η⁻¹ • (y - p) ∈ ∂f(p)`. -/
theorem mem_euclideanProxSet_iff_mem_subdifferential {η : ℝ} {f : E → ℝ} {y p : E}
    (hf : ConvexOn ℝ Set.univ f) (hη : 0 < η) :
    p ∈ euclideanProxSet η f y ↔
      η⁻¹ • (y - p) ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) p := by
  rw [mem_euclideanProxSet_iff_isMinOn, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hmin
    have hconv_η : ConvexOn ℝ Set.univ (fun w ↦ η * f w) := hf.smul hη.le
    have htrans : HasFDerivAt (fun w : E ↦ -((1 / 2 : ℝ) * ‖w - y‖ ^ 2)) (innerSL ℝ (y - p)) p := by
      have hsq : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - y‖ ^ 2) (innerSL ℝ (p - y)) p := by
        have hsub : HasFDerivAt (fun w : E ↦ w - y) (ContinuousLinearMap.id ℝ E) p := by
          rw [← sub_zero (ContinuousLinearMap.id ℝ E)]
          exact (hasFDerivAt_id (𝕜 := ℝ) p).sub (hasFDerivAt_const (𝕜 := ℝ) y p)
        rw [← ContinuousLinearMap.comp_id (innerSL ℝ (p - y))]
        exact (hasFDerivAt_half_norm_sq (p - y)).comp p hsub
      convert hsq.neg using 1
      ext v
      simp only [neg_apply, innerSL_apply_apply, inner_sub_left]
      ring
    have hloc :
        IsLocalMinOn (fun w ↦ η * f w - (-((1 / 2 : ℝ) * ‖w - y‖ ^ 2))) Set.univ p :=
      eventually_nhdsWithin_of_forall fun w _ ↦ by
        have hle : euclideanProxObj η f y p ≤ euclideanProxObj η f y w := hmin (Set.mem_univ w)
        dsimp only [euclideanProxObj_def] at hle ⊢
        linarith
    have htan := hconv_η.add_le_of_isLocalMinOn_sub (Set.mem_univ p) htrans.hasFDerivWithinAt hloc
    intro w
    have htw := htan w (Set.mem_univ w)
    rw [innerSL_apply_apply] at htw
    rw [innerₗ_apply_apply, inner_smul_right, real_inner_comm]
    calc
      f p + η⁻¹ * ⟪y - p, w - p⟫_ℝ = η⁻¹ * (η * f p + ⟪y - p, w - p⟫_ℝ) := by
        field_simp [hη.ne']
      _ ≤ η⁻¹ * (η * f w) := mul_le_mul_of_nonneg_left htw (inv_nonneg.2 hη.le)
      _ = f w := by field_simp [hη.ne']
  · intro hsub w _
    have hw := hsub w
    rw [innerₗ_apply_apply, inner_smul_right, real_inner_comm] at hw
    have hmul : η * f p + ⟪y - p, w - p⟫_ℝ ≤ η * f w := by
      have := mul_le_mul_of_nonneg_left hw hη.le
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this
    have hnorm : ‖w - y‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * ⟪w - p, p - y⟫_ℝ + ‖p - y‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (w - p) (p - y)
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖w - p‖ ^ 2 := by positivity
    have hsub_in : ⟪w - p, p - y⟫_ℝ = -⟪y - p, w - p⟫_ℝ := by
      rw [← neg_sub y p, inner_neg_right, real_inner_comm]
    rw [Set.mem_ofPred_eq, euclideanProxObj_def, euclideanProxObj_def, hnorm, hsub_in]
    linarith

/-- Uniqueness of the Euclidean proximal point: for convex `f` and `η ≥ 0`, `euclideanProxSet η f y`
has at most one element. -/
theorem subsingleton_euclideanProxSet {η : ℝ} {f : E → ℝ} {y : E}
    (hf : ConvexOn ℝ Set.univ f) (hη : 0 ≤ η) :
    (euclideanProxSet η f y).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  rw [mem_euclideanProxSet_iff_isMinOn] at hp₁ hp₂
  let m : E := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hm_sub : m - y = (1 / 2 : ℝ) • (p₁ - y) + (1 / 2 : ℝ) • (p₂ - y) := by
    simp only [m]
    module
  have hpar := parallelogram_law_with_norm ℝ (p₁ - y) (p₂ - y)
  have hdiff : (p₁ - y) + (p₂ - y) = (2 : ℝ) • (m - y) := by
    simp only [hm_sub]
    module
  have hnorm_m : ‖m - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖p₁ - y‖ ^ 2 + (1 / 2 : ℝ) * ‖p₂ - y‖ ^ 2 - (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
      show (p₁ - y) - (p₂ - y) = p₁ - p₂ by abel] at hpar
    linarith
  have hf_m : f m ≤ (1 / 2 : ℝ) * f p₁ + (1 / 2 : ℝ) * f p₂ := by
    simpa only [m, smul_eq_mul] using
      hf.2 (Set.mem_univ p₁) (Set.mem_univ p₂) (by norm_num) (by norm_num) (by norm_num)
  have h1 : euclideanProxObj η f y p₁ ≤ euclideanProxObj η f y m := hp₁ (Set.mem_univ m)
  have h2 : euclideanProxObj η f y p₂ ≤ euclideanProxObj η f y m := hp₂ (Set.mem_univ m)
  rw [euclideanProxObj_def, euclideanProxObj_def] at h1 h2
  have hcomb : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖p₁ - y‖ ^ 2 + η * f p₁) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖p₂ - y‖ ^ 2 + η * f p₂) ≤
      (1 / 2 : ℝ) * ‖m - y‖ ^ 2 + η * f m := by
    linarith
  have hfm_mul : η * f m ≤ (1 / 2 : ℝ) * (η * f p₁) + (1 / 2 : ℝ) * (η * f p₂) := by
    nlinarith [mul_le_mul_of_nonneg_left hf_m hη]
  have hsq_le : ‖p₁ - p₂‖ ^ 2 ≤ 0 := by
    rw [hnorm_m] at hcomb
    linarith
  have hsq_zero : ‖p₁ - p₂‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero))

/-- Differentiable fixed-point characterization of the Euclidean proximal operator: on a Hilbert
space, if `f` is convex on `Set.univ` and differentiable at `p`, and `η > 0`, then
`p ∈ euclideanProxSet η f y ↔ p = y - η • gradient f p`. -/
theorem mem_euclideanProxSet_iff_eq_sub_smul_gradient [CompleteSpace E]
    {η : ℝ} {f : E → ℝ} {y p : E}
    (hf : ConvexOn ℝ Set.univ f) (hη : 0 < η) (hd : DifferentiableAt ℝ f p) :
    p ∈ euclideanProxSet η f y ↔ p = y - η • gradient f p := by
  rw [mem_euclideanProxSet_iff_mem_subdifferential hf hη]
  constructor
  · intro hmem
    have hgrad : gradient f p = η⁻¹ • (y - p) := by
      simpa only [EReal.toReal_coe] using TauCeti.gradient_toReal_eq_of_mem_subdifferential hmem
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hd)
    have hmul : η • gradient f p = y - p := by
      rw [hgrad, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
    exact eq_sub_of_add_eq (by rw [hmul, add_sub_cancel])
  · intro hp
    have hepi : Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ q.2} := by
      classical simpa only [Set.mem_univ, ite_true] using
        TauCeti.convexOn_iff_convex_epigraph_ite.1 hf
    have hgrad : gradient f p ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) p := by
      simpa only [EReal.toReal_coe] using TauCeti.gradient_toReal_mem_subdifferential hepi
        (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hd)
    have hsub_yp : y - p = η • gradient f p := by
      nth_rw 1 [hp]
      abel
    have hinv : η⁻¹ • (y - p) = gradient f p := by
      rw [hsub_yp, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
    rw [hinv]
    exact hgrad

private lemma quadRegularizer_sub_inner_sub_eq {l : ℝ} (hl : l ≠ 0) (θ w : E) :
    (quadRegularizer l w - ⟪θ, w⟫_ℝ) - (quadRegularizer l (l⁻¹ • θ) - ⟪θ, l⁻¹ • θ⟫_ℝ) =
      (l / 2) * ‖w - l⁻¹ • θ‖ ^ 2 := by
  have hnorm : ‖w - l⁻¹ • θ‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, l⁻¹ • θ⟫_ℝ + ‖l⁻¹ • θ‖ ^ 2 :=
    norm_sub_sq_real w (l⁻¹ • θ)
  rw [quadRegularizer_def, quadRegularizer_def, hnorm, inner_smul_right, real_inner_comm w θ,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hl]
  ring

/-- For `λ_t > 0`, `x` minimizes the quadratic-regularized FTRL objective on `Set.univ` iff
`x = (λ t)⁻¹ • giftrlTheta z t`. -/
theorem isMinOn_giftrlObj_quadRegularizer_iff {lam : ℕ → ℝ} {z : ℕ → E} {t : ℕ}
    (hlam : 0 < lam t) (x : E) :
    IsMinOn (giftrlObj (fun k ↦ quadRegularizer (lam k)) z t) Set.univ x ↔
      x = (lam t)⁻¹ • giftrlTheta z t := by
  set x₀ : E := (lam t)⁻¹ • giftrlTheta z t
  have hdiff : ∀ w,
      giftrlObj (fun k ↦ quadRegularizer (lam k)) z t w -
          giftrlObj (fun k ↦ quadRegularizer (lam k)) z t x₀ =
        (lam t / 2) * ‖w - x₀‖ ^ 2 := fun w ↦ by
    rw [giftrlObj_eq_sub_inner_giftrlTheta, giftrlObj_eq_sub_inner_giftrlTheta]
    exact quadRegularizer_sub_inner_sub_eq hlam.ne' (giftrlTheta z t) w
  constructor
  · intro hmin
    have hle : giftrlObj (fun k ↦ quadRegularizer (lam k)) z t x ≤
        giftrlObj (fun k ↦ quadRegularizer (lam k)) z t x₀ := hmin (Set.mem_univ x₀)
    have hsq : (lam t / 2) * ‖x - x₀‖ ^ 2 ≤ 0 := by linarith [hdiff x]
    have hsq0 : ‖x - x₀‖ ^ 2 ≤ 0 := by
      have : 0 < lam t / 2 := half_pos hlam
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  · rintro rfl w _
    have hnn : 0 ≤ (lam t / 2) * ‖w - x₀‖ ^ 2 := by positivity
    rw [Set.mem_ofPred_eq]
    linarith [hdiff w]

/-- Extended-real Fenchel conjugate of `quadRegularizer lam` for `lam > 0`:
`ψ_λ^\star(θ) = ((1 / (2 * lam) * ‖θ‖ ^ 2 : ℝ) : EReal)`. -/
theorem fenchelConjugate_quadRegularizer {lam : ℝ} (hlam : 0 < lam) (θ : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (quadRegularizer lam x : EReal)) θ =
      (((1 / (2 * lam)) * ‖θ‖ ^ 2 : ℝ) : EReal) := by
  have hmin : IsMinOn (fun w ↦ quadRegularizer lam w - ⟪θ, w⟫_ℝ) Set.univ (lam⁻¹ • θ) :=
    fun w _ ↦ by
      have hdiff := quadRegularizer_sub_inner_sub_eq hlam.ne' θ w
      have hnn : 0 ≤ (lam / 2) * ‖w - lam⁻¹ • θ‖ ^ 2 := by positivity
      rw [Set.mem_ofPred_eq]
      linarith
  have hrestrict : (fun x : E ↦ (quadRegularizer lam x : EReal)) =
      restrictToSet (quadRegularizer lam) Set.univ := by
    ext x
    rw [restrictToSet_of_mem _ (Set.mem_univ x)]
  rw [hrestrict, fenchelConjugate_restrictToSet_eq_neg_of_isMinOn (Set.mem_univ _) hmin,
    EReal.coe_eq_coe_iff]
  rw [quadRegularizer_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hlam.ne']
  ring

/-- Real-valued restricted conjugate of `quadRegularizer lam` on `Set.univ` for `lam > 0`. -/
theorem restrictedConj_quadRegularizer_univ {lam : ℝ} (hlam : 0 < lam) (θ : E) :
    restrictedConj (quadRegularizer lam) Set.univ θ = (1 / (2 * lam)) * ‖θ‖ ^ 2 := by
  have hrestrict : restrictToSet (quadRegularizer lam) Set.univ =
      fun x : E ↦ (quadRegularizer lam x : EReal) := by
    ext x
    rw [restrictToSet_of_mem _ (Set.mem_univ x)]
  rw [restrictedConj_def, hrestrict, fenchelConjugate_quadRegularizer hlam, EReal.toReal_coe]

/-- Exact generalized implicit FTRL update with quadratic regularizers expressed via `θ_t`:
`z_t ∈ ∂ℓ_t(x_{t+1}) ↔ x_{t+1} ∈ euclideanProxSet (1 / λ_{t+1}) ℓ_t (λ_{t+1}⁻¹ • θ_t)`. -/
theorem quadRegularizer_exact_update_iff_mem_euclideanProxSet_theta {lam : ℕ → ℝ}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ}
    (hlam_next : 0 < lam (t + 1)) (hℓ : ConvexOn ℝ Set.univ (ℓ t))
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1)) :
    z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) ↔
      x (t + 1) ∈
        euclideanProxSet (1 / lam (t + 1)) (ℓ t) ((lam (t + 1))⁻¹ • giftrlTheta z t) := by
  rw [mem_euclideanProxSet_iff_mem_subdifferential hℓ (one_div_pos.2 hlam_next)]
  have hvec : (1 / lam (t + 1))⁻¹ • ((lam (t + 1))⁻¹ • giftrlTheta z t - x (t + 1)) = z t := by
    rw [hx_next, giftrlTheta_succ, one_div, inv_inv, ← smul_sub, sub_sub_cancel, smul_smul,
      mul_inv_cancel₀ hlam_next.ne', one_smul]
  rw [hvec]

/-- Exact generalized implicit FTRL update with quadratic regularizers expressed via `x_t`:
`z_t ∈ ∂ℓ_t(x_{t+1}) ↔ x_{t+1} ∈ euclideanProxSet (1 / λ_{t+1}) ℓ_t ((λ_t / λ_{t+1}) • x_t)`. -/
theorem quadRegularizer_exact_update_iff_mem_euclideanProxSet {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1))
    (hℓ : ConvexOn ℝ Set.univ (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1)) :
    z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) ↔
      x (t + 1) ∈
        euclideanProxSet (1 / lam (t + 1)) (ℓ t) ((lam t / lam (t + 1)) • x t) := by
  have hpt : (lam t / lam (t + 1)) • x t = (lam (t + 1))⁻¹ • giftrlTheta z t := by
    rw [hx_cur, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hlam_t.ne', one_mul]
  rw [hpt]
  exact quadRegularizer_exact_update_iff_mem_euclideanProxSet_theta hlam_next hℓ hx_next

/-- Inexact generalized implicit FTRL update (`H'_t`) with quadratic regularizers:
`z_t ∈ ∂ℓ_t(λ_t⁻¹ • θ_{t+1}) ↔ λ_t⁻¹ • θ_{t+1} ∈ euclideanProxSet (1 / λ_t) ℓ_t x_t`. -/
theorem quadRegularizer_inexact_update_iff_mem_euclideanProxSet {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t) (hℓ : ConvexOn ℝ Set.univ (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t) :
    z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
        ((lam t)⁻¹ • giftrlTheta z (t + 1)) ↔
      (lam t)⁻¹ • giftrlTheta z (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) := by
  rw [mem_euclideanProxSet_iff_mem_subdifferential hℓ (one_div_pos.2 hlam_t)]
  have hvec : (1 / lam t)⁻¹ • (x t - (lam t)⁻¹ • giftrlTheta z (t + 1)) = z t := by
    rw [hx_cur, giftrlTheta_succ, one_div, inv_inv, ← smul_sub, sub_sub_cancel, smul_smul,
      mul_inv_cancel₀ hlam_t.ne', one_smul]
  rw [hvec]

/-- Rescaling identity for the inexact quadratic update: when
`x_{t+1} = λ_{t+1}⁻¹ • θ_{t+1}` and `λ_t > 0`,
`x_{t+1} = (λ_t / λ_{t+1}) • (λ_t⁻¹ • θ_{t+1})`. -/
theorem quadRegularizer_inexact_update_eq_smul {lam : ℕ → ℝ} {z x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1)) :
    x (t + 1) = (lam t / lam (t + 1)) • ((lam t)⁻¹ • giftrlTheta z (t + 1)) := by
  rw [hx_next, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hlam_t.ne', one_mul]

/-- When `λ_{t+1} = λ_t`, both the exact and inexact generalized implicit FTRL updates with
quadratic regularizers reduce to the Implicit Online Mirror Descent update
`x_{t+1} ∈ euclideanProxSet (1 / λ_t) ℓ_t x_t`. -/
theorem quadRegularizer_updates_eq_implicitOMD_of_lambda_eq {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t) (hlam_eq : lam (t + 1) = lam t)
    (hℓ : ConvexOn ℝ Set.univ (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1)) :
    (x (t + 1) ∈ euclideanProxSet (1 / lam (t + 1)) (ℓ t) ((lam t / lam (t + 1)) • x t) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t)) ∧
      ((lam t)⁻¹ • giftrlTheta z (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t)) ∧
      (z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t)) := by
  have hnext_eq : (lam t)⁻¹ • giftrlTheta z (t + 1) = x (t + 1) := by
    rw [hx_next, hlam_eq]
  have h1 :
      x (t + 1) ∈ euclideanProxSet (1 / lam (t + 1)) (ℓ t) ((lam t / lam (t + 1)) • x t) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) := by
    rw [hlam_eq, div_self hlam_t.ne', one_smul]
  have h2 :
      (lam t)⁻¹ • giftrlTheta z (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) := by
    rw [hnext_eq]
  have h3 :
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) ↔
        x (t + 1) ∈ euclideanProxSet (1 / lam t) (ℓ t) (x t) := by
    simpa only [hnext_eq] using
      quadRegularizer_inexact_update_iff_mem_euclideanProxSet hlam_t hℓ hx_cur
  exact ⟨h1, h2, h3⟩

/-- Direct `TauCeti.proximalMap` equality form of the exact quadratic generalized implicit FTRL
update (`\label{eq:prox_ftrl_2}`) on a Hilbert space:
`x_{t+1} = prox_{ℓ_t / λ_{t+1}} ((λ_t / λ_{t+1}) • x_t)`. -/
theorem quadRegularizer_exact_update_eq_proximalMap [CompleteSpace E] {lam : ℕ → ℝ}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1))
    (hz : z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    x (t + 1) =
      TauCeti.proximalMap (fun w ↦ (ℓ t w : EReal)) ⟨1 / lam (t + 1), by positivity⟩
        ((lam t / lam (t + 1)) • x t) :=
  (mem_euclideanProxSet_iff_eq_proximalMap
    (η := ⟨1 / lam (t + 1), by positivity⟩) (one_div_pos.2 hlam_next) hℓ_conv hℓ_lsc).1
    ((quadRegularizer_exact_update_iff_mem_euclideanProxSet hlam_t hlam_next hℓ_conv hx_cur
      hx_next).1 hz)

/-- Direct `TauCeti.proximalMap` equality form of the inexact quadratic generalized implicit FTRL
update (`\label{eq:prox_ftrl_1}`) on a Hilbert space:
`x_{t+1} = (λ_t / λ_{t+1}) • prox_{ℓ_t / λ_t} (x_t)`. -/
theorem quadRegularizer_inexact_update_eq_smul_proximalMap [CompleteSpace E] {lam : ℕ → ℝ}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t)
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1))
    (hz : z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
      ((lam t)⁻¹ • giftrlTheta z (t + 1))) :
    x (t + 1) =
      (lam t / lam (t + 1)) •
        TauCeti.proximalMap (fun w ↦ (ℓ t w : EReal)) ⟨1 / lam t, by positivity⟩ (x t) := by
  have hprox :
      (lam t)⁻¹ • giftrlTheta z (t + 1) =
        TauCeti.proximalMap (fun w ↦ (ℓ t w : EReal)) ⟨1 / lam t, by positivity⟩ (x t) :=
    (mem_euclideanProxSet_iff_eq_proximalMap
      (η := ⟨1 / lam t, by positivity⟩) (one_div_pos.2 hlam_t) hℓ_conv hℓ_lsc).1
      ((quadRegularizer_inexact_update_iff_mem_euclideanProxSet hlam_t hℓ_conv hx_cur).1 hz)
  rw [quadRegularizer_inexact_update_eq_smul hlam_t hx_next, hprox]

/-- Direct `TauCeti.proximalMap` equality form (`\label{eq:prox_omd}`) when `λ_{t+1} = λ_t`:
both exact and inexact quadratic updates equal `prox_{ℓ_t / λ_t} (x_t)`. -/
theorem quadRegularizer_updates_eq_proximalMap_of_lambda_eq [CompleteSpace E] {lam : ℕ → ℝ}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {t : ℕ} (hlam_t : 0 < lam t) (hlam_eq : lam (t + 1) = lam t)
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t))
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta z t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta z (t + 1))
    (hz : z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    x (t + 1) =
      TauCeti.proximalMap (fun w ↦ (ℓ t w : EReal)) ⟨1 / lam t, by positivity⟩ (x t) := by
  have h := quadRegularizer_inexact_update_eq_smul_proximalMap hlam_t hℓ_conv hℓ_lsc hx_cur hx_next
    (by rwa [hx_next, hlam_eq] at hz)
  rwa [hlam_eq, div_self hlam_t.ne', one_smul] at h

end Proximal

/-! ### Concrete non-degenerate proximal equivalence witness -/

section ConcreteWitness

private lemma quad1d_loss_convexOn :
    ConvexOn ℝ Set.univ (fun w : ℝ ↦ (1 / 2 : ℝ) * (w - 1) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : (a * x + b * y - 1) ^ 2 =
      a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - a * b * (x - y) ^ 2 := by
    have hx : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc
        a * x + b * y - 1 = a * x + b * y - (a + b) * 1 := by rw [hab, one_mul]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [hx]
    have ha' : a ^ 2 = a * (1 - b) := by
      calc
        a ^ 2 = a * (a + b - b) := by ring
        _ = a * (1 - b) := by rw [hab]
    have hb' : b ^ 2 = b * (1 - a) := by
      calc
        b ^ 2 = b * (a + b - a) := by ring
        _ = b * (1 - a) := by rw [hab]
    calc
      (a * (x - 1) + b * (y - 1)) ^ 2 =
          a ^ 2 * (x - 1) ^ 2 + 2 * a * b * (x - 1) * (y - 1) + b ^ 2 * (y - 1) ^ 2 := by ring
      _ = a * (1 - b) * (x - 1) ^ 2 + 2 * a * b * (x - 1) * (y - 1) +
            b * (1 - a) * (y - 1) ^ 2 := by rw [ha', hb']
      _ = a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - a * b * (x - y) ^ 2 := by ring
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  nlinarith

/-- Concrete non-degenerate witness on `E = ℝ` with `V = Set.univ`, unit quadratic regularizers
`ψ_t(x) = (1 / 2) x^2`, and quadratic loss `ℓ_t(x) = (1 / 2)(x - 1)^2`, verifying both
`Papers.«arxiv-2306.00201».isMin_giftrlHEReal_iff_mem_subdifferential_next` and
`Papers.«arxiv-2306.00201».quadRegularizer_exact_update_eq_proximalMap`. -/
theorem proximal_equivalence_concrete_witness :
    let lam : ℕ → ℝ := fun _ ↦ 1
    let ψ : ℕ → ℝ → ℝ := fun t ↦ quadRegularizer (lam t)
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * (w - 1) ^ 2
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else 1 / 2
    let z : ℕ → ℝ := fun _ ↦ -1 / 2
    IsMinOn (giftrlHEReal ψ Set.univ ℓ z 0) Set.univ (z 0) ∧
      z 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 1) ∧
      x 1 =
        TauCeti.proximalMap (fun w ↦ (ℓ 0 w : EReal)) ⟨1 / lam 1, by norm_num [lam]⟩
          ((lam 0 / lam 1) • x 0) := by
  intro lam ψ ℓ x z
  have hlam0 : 0 < lam 0 := by norm_num [lam]
  have hlam1 : 0 < lam 1 := by norm_num [lam]
  have hx0 : x 0 = (lam 0)⁻¹ • giftrlTheta z 0 := by norm_num [lam, x]
  have hx1 : x 1 = (lam 1)⁻¹ • giftrlTheta z 1 := by
    norm_num [giftrlTheta_succ, lam, x, z]
  have hz_mem : z 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 1) := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply, real_inner_comm]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsq : 0 ≤ (w - x 1) ^ 2 := sq_nonneg _
    have hid : (1 / 2 : ℝ) * (w - 1) ^ 2 - ((1 / 2 : ℝ) * (x 1 - 1) ^ 2 + (w - x 1) * z 0) =
        (1 / 2 : ℝ) * (w - x 1) ^ 2 := by
      norm_num [x, z]
      ring
    dsimp only [ℓ]
    linarith
  have hψ_fin : ∀ θ' : ℝ,
      TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 1) Set.univ) θ' ≠ ⊤ := by
    intro θ'
    have hr : restrictToSet (ψ 1) Set.univ = fun w : ℝ ↦ (quadRegularizer (lam 1) w : EReal) := by
      ext w
      rw [restrictToSet_of_mem _ (Set.mem_univ w)]
    rw [hr, fenchelConjugate_quadRegularizer hlam1]
    exact EReal.coe_ne_top _
  have hmin1 : IsMinOn (giftrlObj ψ z 1) Set.univ (x 1) :=
    (isMinOn_giftrlObj_quadRegularizer_iff hlam1 (x 1)).2 hx1
  have hdiff : DifferentiableAt ℝ (restrictedConj (ψ 1) Set.univ) (giftrlTheta z 0 - z 0) := by
    have hr : restrictedConj (ψ 1) Set.univ = fun θ' : ℝ ↦ (1 / (2 * lam 1)) * θ' ^ 2 := by
      ext θ'
      rw [restrictedConj_quadRegularizer_univ hlam1, Real.norm_eq_abs, sq_abs]
    rw [hr]
    simpa only [sq, Pi.mul_apply, id_eq] using
      ((differentiableAt_id (x := giftrlTheta z 0 - z 0)).mul differentiableAt_id).const_mul _
  have hℓ_lsc : LowerSemicontinuous (ℓ 0) :=
    (((continuous_id.sub continuous_const).pow 2).const_mul _).lowerSemicontinuous
  have hmin_H : IsMinOn (giftrlHEReal ψ Set.univ ℓ z 0) Set.univ (z 0) :=
    (isMin_giftrlHEReal_iff_mem_subdifferential_next Set.univ_nonempty hψ_fin (Set.mem_univ _)
      hmin1 hdiff quad1d_loss_convexOn hℓ_lsc).2 hz_mem
  have hprox :
      x 1 =
        TauCeti.proximalMap (fun w ↦ (ℓ 0 w : EReal)) ⟨1 / lam 1, by norm_num [lam]⟩
          ((lam 0 / lam 1) • x 0) :=
    quadRegularizer_exact_update_eq_proximalMap hlam0 hlam1 quad1d_loss_convexOn hℓ_lsc
      hx0 hx1 hz_mem
  exact ⟨hmin_H, hz_mem, hprox⟩

end ConcreteWitness

end Papers.arxiv_2306_00201
end
