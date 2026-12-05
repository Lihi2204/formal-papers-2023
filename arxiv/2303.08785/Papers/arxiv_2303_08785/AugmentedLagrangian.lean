/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex
   Optimization", arXiv:2303.08785, https://arxiv.org/abs/2303.08785. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_08785/README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2303_08785.InexactGradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Gradient-Based Inexact Augmented Lagrangian Method (`GIALM`)

Formalization of Subsection 4.2 of Pham Duy Khanh, Boris S. Mordukhovich, and Dat Ba Tran,
*A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex Optimization*
(`arXiv:2303.08785`), establishing the primal–dual Lagrangian and augmented Lagrangian framework
for linearly equality-constrained nonsmooth convex programs, the quadratic proximal variational
representation of the augmented Lagrangian, Sion minimax duality and the proximal error bound
connecting primal augmented-Lagrangian suboptimality to the dual proximal operator, finite
termination of the inner backtracking loop at non-optimal dual iterates, and global primal–dual
convergence and Kurdyka–Łojasiewicz (`KL`) convergence rates of `GIALM`.

All results are formulated on real Hilbert spaces
`{E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` and
`[NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]` (with `[FiniteDimensional ℝ F]`
where local compactness of the multiplier space is invoked in Sion's minimax theorem), which
specializes directly to `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.

## Main declarations

* `PrimalConstrainedMin`, `lagrangianEReal`, `augLagrangianEReal`, `dualLagrangeFn`,
  `negDualLagrangeFn`, `DualConstrainedMax`: primal equality-constrained minimization, extended-real
  Lagrangian and augmented Lagrangian, dual Lagrange function, negated dual objective, and dual
  maximization.
* `lowerSemicontinuous_negDualLagrangeFn`, `convex_epigraph_negDualLagrangeFn`,
  `isProper_negDualLagrangeFn`, `dualConstrainedMax_iff_zero_mem_subdifferential_negDual`,
  `dualConstrainedMax_iff_proximalMap_negDual_eq_self`: lower semicontinuity, epigraph convexity,
  properness, and Fermat/proximal optimality characterizations for the dual problem.
* `augLagrangianEReal_eq_iSup_lagrangianEReal`: quadratic proximal variational representation of
  the augmented Lagrangian.
* `iInf_augLagrangianEReal_eq_iSup_dualLagrangeFn`,
  `coe_div_norm_sub_proximalMap_negDual_sq_add_iInf_le`,
  `div_norm_sub_proximalMap_negDual_sq_le`: Sion minimax identity and proximal error bound
  relating augmented-Lagrangian suboptimality to `TauCeti.proximalMap (negDualLagrangeFn h A b)`.
* `IsGIALMStepAccept`, `IsGIALMSequence`, `exists_isGIALMStepAccept_of_not_dualConstrainedMax`:
  `GIALM` acceptance criterion, trajectories, and finite backtracking termination.
* `IsGIALMSequence.toIsIGDSequence_moreauEnvelope`, `gialm_convergence_dichotomy`,
  `gialm_dual_isMaxOn_of_mapClusterPt`, `gialm_primal_min_of_bounded_of_mapClusterPt`,
  `gialm_tendsto_of_hasAbsilKLAt`, `gialm_rates_of_hasAbsilKLPowerAt`: reduction to `IGD` on the
  dual Moreau envelope, global primal–dual convergence dichotomy, and `KL` convergence rates.
* `exists_euclidean_gialm_linear_witness`: concrete non-vacuity benchmark on
  `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

From `main.tex` (`arXiv:2303.08785`), Subsection 4.2 (lines 650–840):

* Primal problem `(P)`, Lagrangian `\eqref{lagrange}`, dual problem `(D)`
  (`\label{main problem}`,
  lines 653–675): `PrimalConstrainedMin`, `lagrangianEReal`, `augLagrangianEReal`,
  `dualLagrangeFn`, `negDualLagrangeFn`, `DualConstrainedMax`,
  `lowerSemicontinuous_negDualLagrangeFn`, `convex_epigraph_negDualLagrangeFn`,
  `isProper_negDualLagrangeFn`, `dualConstrainedMax_iff_zero_mem_subdifferential_negDual`,
  `dualConstrainedMax_iff_proximalMap_negDual_eq_self`.
* Algorithm 3 (`GIALM`, lines 680–695):
  `IsGIALMStepAccept`, `IsGIALMSequence`.
* Proposition 4.5 (`\label{two lagrange rela}`, lines 700–718):
  `augLagrangianEReal_eq_iSup_lagrangianEReal`.
* Proposition 4.6 (`\label{theo rockafellar}`,
  lines 722–763): `iInf_augLagrangianEReal_eq_iSup_dualLagrangeFn`,
  `coe_div_norm_sub_proximalMap_negDual_sq_add_iInf_le`,
  `div_norm_sub_proximalMap_negDual_sq_le`.
* Remark 4.7 (`\label{find xk+1 gk}`, lines 765–779):
  `exists_isGIALMStepAccept_of_not_dualConstrainedMax`.
* Theorem 4.8 (`\label{theo alm}`, lines 783–839):
  `IsGIALMSequence.toIsIGDSequence_moreauEnvelope`, `gialm_convergence_dichotomy`,
  `gialm_dual_isMaxOn_of_mapClusterPt`, `gialm_primal_min_of_bounded_of_mapClusterPt`,
  `gialm_tendsto_of_hasAbsilKLAt`, `gialm_rates_of_hasAbsilKLPowerAt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Asymptotics Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_08785

open Optimization

/-! ### Primal–dual Lagrangian, augmented Lagrangian, and dual optimality -/

section ProblemAndDual

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Global optimality predicate for the linearly equality-constrained primal problem `(P)`:
`minimize h(x) subject to A x = b`. -/
def PrimalConstrainedMin (h : E → EReal) (A : E →L[ℝ] F) (b : F) (xBar : E) : Prop :=
  A xBar = b ∧ h xBar ≠ ⊤ ∧ ∀ x : E, A x = b → h xBar ≤ h x

/-- Definitional unfolding of `PrimalConstrainedMin`. -/
theorem primalConstrainedMin_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (xBar : E) :
    PrimalConstrainedMin h A b xBar = (A xBar = b ∧ h xBar ≠ ⊤ ∧ ∀ x : E, A x = b → h xBar ≤ h x) :=
  rfl

@[simp, grind =]
theorem primalConstrainedMin_iff {h : E → EReal} {A : E →L[ℝ] F} {b : F} {xBar : E} :
    PrimalConstrainedMin h A b xBar ↔ A xBar = b ∧ h xBar ≠ ⊤ ∧ ∀ x : E, A x = b → h xBar ≤ h x :=
  Iff.rfl

/-- Extended-real Lagrange function `ℓ(x, y) = h(x) + ⟪y, A x - b⟫` for `(P)`. -/
def lagrangianEReal (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x : E) (y : F) : EReal :=
  h x + ((⟪y, A x - b⟫ : ℝ) : EReal)

/-- Definitional unfolding of `lagrangianEReal`. -/
theorem lagrangianEReal_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x : E) (y : F) :
    lagrangianEReal h A b x y = h x + ((⟪y, A x - b⟫ : ℝ) : EReal) := rfl

@[simp, grind =]
theorem lagrangianEReal_apply (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x : E) (y : F) :
    lagrangianEReal h A b x y = h x + ((⟪y, A x - b⟫ : ℝ) : EReal) := rfl

/-- Extended-real augmented Lagrangian `L_ρ(x, y) = ℓ(x, y) + (ρ / 2) * ‖A x - b‖ ^ 2`. -/
def augLagrangianEReal (h : E → EReal) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (y : F) : EReal :=
  lagrangianEReal h A b x y + (((ρ / 2) * ‖A x - b‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `augLagrangianEReal`. -/
theorem augLagrangianEReal_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (y : F) :
    augLagrangianEReal h A b ρ x y =
      lagrangianEReal h A b x y + (((ρ / 2) * ‖A x - b‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem augLagrangianEReal_apply (h : E → EReal) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (y : F) :
    augLagrangianEReal h A b ρ x y =
      lagrangianEReal h A b x y + (((ρ / 2) * ‖A x - b‖ ^ 2 : ℝ) : EReal) := rfl

/-- Dual Lagrange function `d(y) = ⨅ x : E, ℓ(x, y)`. -/
def dualLagrangeFn (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) : EReal :=
  ⨅ x : E, lagrangianEReal h A b x y

/-- Definitional unfolding of `dualLagrangeFn`. -/
theorem dualLagrangeFn_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) :
    dualLagrangeFn h A b y = ⨅ x : E, lagrangianEReal h A b x y := rfl

@[simp, grind =]
theorem dualLagrangeFn_apply (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) :
    dualLagrangeFn h A b y = ⨅ x : E, lagrangianEReal h A b x y := rfl

/-- Negated dual Lagrange function `g(y) = -d(y)` to be minimized over `F`. -/
def negDualLagrangeFn (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) : EReal :=
  -dualLagrangeFn h A b y

/-- Definitional unfolding of `negDualLagrangeFn`. -/
theorem negDualLagrangeFn_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) :
    negDualLagrangeFn h A b y = -dualLagrangeFn h A b y := rfl

@[simp, grind =]
theorem negDualLagrangeFn_apply (h : E → EReal) (A : E →L[ℝ] F) (b : F) (y : F) :
    negDualLagrangeFn h A b y = -dualLagrangeFn h A b y := rfl

/-- Global optimality predicate for the unconstrained dual problem `(D)`:
`maximize d(y) subject to y ∈ F`. -/
def DualConstrainedMax (h : E → EReal) (A : E →L[ℝ] F) (b : F) (yBar : F) : Prop :=
  IsMaxOn (dualLagrangeFn h A b) Set.univ yBar

/-- Definitional unfolding of `DualConstrainedMax`. -/
theorem dualConstrainedMax_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (yBar : F) :
    DualConstrainedMax h A b yBar = IsMaxOn (dualLagrangeFn h A b) Set.univ yBar := rfl

@[simp, grind =]
theorem dualConstrainedMax_iff {h : E → EReal} {A : E →L[ℝ] F} {b : F} {yBar : F} :
    DualConstrainedMax h A b yBar ↔ ∀ y : F, dualLagrangeFn h A b y ≤ dualLagrangeFn h A b yBar :=
  isMaxOn_univ_iff

private lemma neg_iInf_ereal {ι : Sort*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, -u i := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le u i))
  rw [EReal.neg_le]
  exact le_iInf fun i ↦ EReal.neg_le.2 (le_iSup (fun j ↦ -u j) i)

/-- The negated dual Lagrange function `negDualLagrangeFn h A b` is always lower semicontinuous. -/
theorem lowerSemicontinuous_negDualLagrangeFn (h : E → EReal) (A : E →L[ℝ] F) (b : F) :
    LowerSemicontinuous (negDualLagrangeFn h A b) := by
  have heq : negDualLagrangeFn h A b = fun y ↦ ⨆ x : E, -(lagrangianEReal h A b x y) := by
    ext y; exact neg_iInf_ereal (fun x ↦ lagrangianEReal h A b x y)
  rw [heq]
  refine lowerSemicontinuous_iSup fun x ↦ ?_
  induction hx : h x with
  | bot =>
    have hc : (fun y : F ↦ -(lagrangianEReal h A b x y)) = fun _ ↦ (⊤ : EReal) := by
      ext y; simp [hx]
    rw [hc]; exact lowerSemicontinuous_const
  | top =>
    have hc : (fun y : F ↦ -(lagrangianEReal h A b x y)) = fun _ ↦ (⊥ : EReal) := by
      ext y; simp [hx]
    rw [hc]; exact lowerSemicontinuous_const
  | coe r =>
    have hc : (fun y : F ↦ -(lagrangianEReal h A b x y)) =
        fun y : F ↦ ((-(r + ⟪y, A x - b⟫) : ℝ) : EReal) := by
      ext y; simp [hx, ← EReal.coe_add, ← EReal.coe_neg]
    rw [hc]
    exact (continuous_coe_real_ereal.comp
      (continuous_const.add (continuous_id.inner continuous_const)).neg).lowerSemicontinuous

/-- The negated dual Lagrange function `negDualLagrangeFn h A b` always has convex real epigraph. -/
theorem convex_epigraph_negDualLagrangeFn (h : E → EReal) (A : E →L[ℝ] F) (b : F) :
    Convex ℝ {p : F × ℝ | negDualLagrangeFn h A b p.1 ≤ p.2} := by
  have heq : {p : F × ℝ | negDualLagrangeFn h A b p.1 ≤ p.2} =
      ⋂ x : E, {p : F × ℝ | -(lagrangianEReal h A b x p.1) ≤ p.2} := by
    ext p
    simp only [negDualLagrangeFn_apply, dualLagrangeFn_apply, neg_iInf_ereal, iSup_le_iff,
      mem_ofPred_eq, mem_iInter]
  rw [heq]
  refine convex_iInter fun x ↦ ?_
  induction hx : h x with
  | bot =>
    have hempty : {p : F × ℝ | -(lagrangianEReal h A b x p.1) ≤ p.2} = ∅ := by
      ext p; simp [hx]
    rw [hempty]; exact convex_empty
  | top =>
    have huniv : {p : F × ℝ | -(lagrangianEReal h A b x p.1) ≤ p.2} = Set.univ := by
      ext p; simp [hx]
    rw [huniv]; exact convex_univ
  | coe r =>
    intro p₁ hp₁ p₂ hp₂ a c ha hc hac
    simp only [mem_ofPred_eq, lagrangianEReal_apply, hx, ← EReal.coe_add, ← EReal.coe_neg,
      EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hc,
      show a * r + c * r = r by rw [← add_mul, hac, one_mul]]

/-- Whenever the primal problem admits a feasible point `x₀` (`A x₀ = b`, `h x₀ ≠ ⊤`) and the dual
function is not identically `⊥` (`∃ y₀, dualLagrangeFn h A b y₀ ≠ ⊥`), `negDualLagrangeFn h A b` is
`TauCeti.IsProper`. -/
theorem isProper_negDualLagrangeFn {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    (hfeas : ∃ x₀ : E, A x₀ = b ∧ h x₀ ≠ ⊤) (hdual : ∃ y₀ : F, dualLagrangeFn h A b y₀ ≠ ⊥) :
    TauCeti.IsProper (negDualLagrangeFn h A b) := by
  obtain ⟨x₀, hx₀A, hx₀_top⟩ := hfeas
  obtain ⟨y₀, hy₀_bot⟩ := hdual
  rw [TauCeti.isProper_iff]
  refine ⟨fun y ↦ ?_, y₀, ?_⟩
  · rw [negDualLagrangeFn_apply, ne_eq, EReal.neg_eq_bot_iff]
    refine ne_top_of_le_ne_top hx₀_top ?_
    calc dualLagrangeFn h A b y ≤ lagrangianEReal h A b x₀ y := iInf_le _ x₀
      _ = h x₀ := by simp [hx₀A]
  · rw [negDualLagrangeFn_apply, ne_eq, EReal.neg_eq_top_iff]
    exact hy₀_bot

/-- Dual Fermat optimality rule: when `negDualLagrangeFn h A b` is proper, `yBar` solves `(D)` iff
`0 ∈ subdifferential (innerₗ F) (negDualLagrangeFn h A b) yBar`. -/
theorem dualConstrainedMax_iff_zero_mem_subdifferential_negDual {h : E → EReal} {A : E →L[ℝ] F}
    {b : F} (hg : TauCeti.IsProper (negDualLagrangeFn h A b)) (yBar : F) :
    DualConstrainedMax h A b yBar ↔
      (0 : F) ∈ TauCeti.subdifferential (innerₗ F) (negDualLagrangeFn h A b) yBar := by
  rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ F) hg yBar, dualConstrainedMax_iff]
  refine forall_congr' fun y ↦ ?_
  rw [negDualLagrangeFn_apply, negDualLagrangeFn_apply, EReal.neg_le_neg_iff]

/-- Dual proximal fixed-point characterization: when `negDualLagrangeFn h A b` is proper and
`0 < τ`, `yBar` solves `(D)` iff `TauCeti.proximalMap (negDualLagrangeFn h A b) τ yBar = yBar`. -/
theorem dualConstrainedMax_iff_proximalMap_negDual_eq_self [CompleteSpace F] {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} (hg : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0}
    (hτ : 0 < τ) (yBar : F) :
    DualConstrainedMax h A b yBar ↔
      TauCeti.proximalMap (negDualLagrangeFn h A b) τ yBar = yBar := by
  rw [TauCeti.proximalMap_eq_self_iff_zero_mem_subdifferential hg
      (convex_epigraph_negDualLagrangeFn h A b) (lowerSemicontinuous_negDualLagrangeFn h A b) hτ
      yBar,
    dualConstrainedMax_iff_zero_mem_subdifferential_negDual hg yBar]

end ProblemAndDual

/-! ### Quadratic proximal representation of the augmented Lagrangian (Proposition 4.5) -/

section AugmentedLagrangianRepresentation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Proposition 4.5**: for every `z : E`, `η : F`, and `0 < ρ`,
`augLagrangianEReal h A b ρ z η =`
`⨆ w : F, (lagrangianEReal h A b z w - (1 / (2 * ρ)) * ‖w - η‖ ^ 2)`.
-/
theorem augLagrangianEReal_eq_iSup_lagrangianEReal (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    {ρ : ℝ} (hρ : 0 < ρ) (z : E) (η : F) :
    augLagrangianEReal h A b ρ z η =
      ⨆ w : F, (lagrangianEReal h A b z w - (((1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal)) := by
  induction hz : h z with
  | bot =>
    simp [hz]
  | top =>
    simp only [augLagrangianEReal_apply, lagrangianEReal_apply, hz, EReal.top_add_coe,
      EReal.top_sub_coe, iSup_const]
  | coe r =>
    set v : F := A z - b
    have hsq_id (w : F) :
        r + ⟪w, v⟫ - (1 / (2 * ρ)) * ‖w - η‖ ^ 2 =
          (r + ⟪η, v⟫ + (ρ / 2) * ‖v‖ ^ 2) - (1 / (2 * ρ)) * ‖(w - η) - ρ • v‖ ^ 2 := by
      have hnorm : ‖(w - η) - ρ • v‖ ^ 2 =
          ‖w - η‖ ^ 2 - 2 * ρ * ⟪w, v⟫ + 2 * ρ * ⟪η, v⟫ + ρ ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul,
          Real.norm_of_nonneg hρ.le, mul_pow]
        ring
      rw [hnorm]; field_simp [hρ.ne']; ring
    have hlhs : augLagrangianEReal h A b ρ z η =
        ((r + ⟪η, v⟫ + (ρ / 2) * ‖v‖ ^ 2 : ℝ) : EReal) := by
      simp only [augLagrangianEReal_apply, lagrangianEReal_apply, v, hz, ← EReal.coe_add]
    have hrhs (w : F) :
        lagrangianEReal h A b z w - (((1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal) =
          ((r + ⟪w, v⟫ - (1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal) := by
      simp only [lagrangianEReal_apply, v, hz, ← EReal.coe_add, ← EReal.coe_sub]
    rw [hlhs]
    refine le_antisymm ?_ (iSup_le fun w ↦ ?_)
    · refine le_iSup_of_le (η + ρ • v) ?_
      rw [hrhs, hsq_id, EReal.coe_le_coe_iff]
      simp
    · rw [hrhs, hsq_id, EReal.coe_le_coe_iff]
      have hnn : 0 ≤ (1 / (2 * ρ)) * ‖(w - η) - ρ • v‖ ^ 2 := by positivity
      linarith

end AugmentedLagrangianRepresentation

/-! ### Minimax duality and proximal augmented-Lagrangian inequality (Proposition 4.6) -/

section MinimaxAndProximalBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def augSionKernel (h : E → EReal) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (η : F)
    (z : E) (w : F) : EReal :=
  lagrangianEReal h A b z w - (((1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal)

private lemma augSionKernel_of_ne_top (h : E → EReal) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (η : F)
    {z : E} (hz_bot : h z ≠ ⊥) (hz_top : h z ≠ ⊤) (w : F) :
    augSionKernel h A b ρ η z w =
      (((h z).toReal + ⟪w, A z - b⟫ - (1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal) := by
  have hz_eq : h z = ((h z).toReal : EReal) := (EReal.coe_toReal hz_top hz_bot).symm
  conv_lhs => rw [augSionKernel, lagrangianEReal_apply, hz_eq, ← EReal.coe_add, ← EReal.coe_sub]

/-- **Sion minimax duality for the augmented Lagrangian**: when `F` is finite-dimensional, `h` is
proper, lower semicontinuous, and convex, and `0 < ρ`,
`⨅ z : E, augLagrangianEReal h A b ρ z η =`
`⨆ w : F, (dualLagrangeFn h A b w - (1 / (2 * ρ)) * ‖w - η‖ ^ 2)`.
-/
theorem iInf_augLagrangianEReal_eq_iSup_dualLagrangeFn [FiniteDimensional ℝ F] {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (_hh_lsc : LowerSemicontinuous h) (A : E →L[ℝ] F) (b : F) {ρ : ℝ} (hρ : 0 < ρ) (η : F) :
    (⨅ z : E, augLagrangianEReal h A b ρ z η) =
      ⨆ w : F, (dualLagrangeFn h A b w - (((1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal)) := by
  have hlhs_eq : (⨅ z : E, augLagrangianEReal h A b ρ z η) =
      ⨅ z : E, ⨆ w : F, augSionKernel h A b ρ η z w :=
    iInf_congr fun z ↦ augLagrangianEReal_eq_iSup_lagrangianEReal h A b hρ z η
  have hrhs_eq :
      (⨆ w : F, (dualLagrangeFn h A b w - (((1 / (2 * ρ)) * ‖w - η‖ ^ 2 : ℝ) : EReal))) =
        ⨆ w : F, ⨅ z : E, augSionKernel h A b ρ η z w :=
    iSup_congr fun w ↦ (EReal.iInf_sub_coe (fun z ↦ lagrangianEReal h A b z w) _).symm
  rw [hlhs_eq, hrhs_eq]
  refine le_antisymm ?_ (iSup_iInf_le_iInf_iSup _)
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  induction t with
  | bot => exact bot_le
  | top => exact (not_lt_of_ge le_top ht).elim
  | coe t =>
    let U : Set (F × ℝ) := {p | p.2 + ⟪η, p.1⟫ + (ρ / 2) * ‖p.1‖ ^ 2 < t}
    let C : Set (F × ℝ) := {p | ∃ z : E, A z - b = p.1 ∧ h z ≤ (p.2 : EReal)}
    have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hU_conv : Convex ℝ U := by
      intro p₁ hp₁ p₂ hp₂ a c ha hc hac
      simp only [U, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, inner_add_right, real_inner_smul_right] at hp₁ hp₂ ⊢
      have htri : ‖a • p₁.1 + c • p₂.1‖ ≤ a * ‖p₁.1‖ + c * ‖p₂.1‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc])
      have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖p₁.1‖ ^ 2 + c * ‖p₂.1‖ ^ 2 - (a * ‖p₁.1‖ + c * ‖p₂.1‖) ^ 2 =
          a * c * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by
        conv_lhs => rw [← mul_one (a * ‖p₁.1‖ ^ 2), ← mul_one (c * ‖p₂.1‖ ^ 2), ← hac]
        ring
      have hconv_sq : (a * ‖p₁.1‖ + c * ‖p₂.1‖) ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + c * ‖p₂.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖p₁.1‖ - ‖p₂.1‖), mul_nonneg ha hc]
      calc a * p₁.2 + c * p₂.2 + (a * ⟪η, p₁.1⟫ + c * ⟪η, p₂.1⟫) +
              (ρ / 2) * ‖a • p₁.1 + c • p₂.1‖ ^ 2
          ≤ a * p₁.2 + c * p₂.2 + (a * ⟪η, p₁.1⟫ + c * ⟪η, p₂.1⟫) +
              (ρ / 2) * (a * ‖p₁.1‖ ^ 2 + c * ‖p₂.1‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsq_tri.trans hconv_sq) (by positivity))
        _ = a * (p₁.2 + ⟪η, p₁.1⟫ + (ρ / 2) * ‖p₁.1‖ ^ 2) +
              c * (p₂.2 + ⟪η, p₂.1⟫ + (ρ / 2) * ‖p₂.1‖ ^ 2) := by ring
        _ < a * t + c * t := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp only [zero_mul, zero_add] at hac ⊢
              subst hac
              simpa using hp₂
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha_pos)
                (mul_le_mul_of_nonneg_left hp₂.le hc)
        _ = t := by rw [← add_mul, hac, one_mul]
    have hC_conv : Convex ℝ C := by
      rintro p₁ ⟨z₁, hz₁A, hz₁h⟩ p₂ ⟨z₂, hz₂A, hz₂h⟩ a c ha hc hac
      refine ⟨a • z₁ + c • z₂, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, ← hz₁A, ← hz₂A]
        calc a • A z₁ + c • A z₂ - b =
              a • A z₁ + c • A z₂ - (a + c) • b := by rw [hac, one_smul]
          _ = a • (A z₁ - b) + c • (A z₂ - b) := by module
      · have hz₁mem : (z₁, p₁.2) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := hz₁h
        have hz₂mem : (z₂, p₂.2) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := hz₂h
        exact hh_conv hz₁mem hz₂mem ha hc hac
    have hDisj : Disjoint U C := by
      rw [Set.disjoint_left]
      rintro p hpU ⟨z, hzA, hzh⟩
      simp only [U, mem_ofPred_eq] at hpU
      have hle : augLagrangianEReal h A b ρ z η ≤
          ((p.2 + ⟪η, p.1⟫ + (ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) := by
        rw [augLagrangianEReal_apply, lagrangianEReal_apply, hzA, EReal.coe_add, EReal.coe_add]
        exact add_le_add_left (add_le_add_left hzh _) _
      have hlt_all : augLagrangianEReal h A b ρ z η < (t : EReal) :=
        hle.trans_lt (EReal.coe_lt_coe_iff.2 hpU)
      have hinf_le : (⨅ z' : E, augLagrangianEReal h A b ρ z' η) ≤
          augLagrangianEReal h A b ρ z η := iInf_le _ z
      rw [hlhs_eq] at hinf_le
      exact not_lt_of_ge (hinf_le.trans hlt_all.le) ht
    obtain ⟨f, s, hfU, hfC⟩ := geometric_hahn_banach_open hU_conv hU_open hC_conv hDisj
    let ξ : F := (InnerProductSpace.toDual ℝ F).symm (f.comp (ContinuousLinearMap.inl ℝ F ℝ))
    let α : ℝ := f (0, 1)
    have hf_decomp (u : F) (r : ℝ) : f (u, r) = ⟪ξ, u⟫ + α * r := by
      have hpair : (u, r) = (u, 0) + r • (0, (1 : ℝ)) := by ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm r α]
      congr 1
      exact (ContinuousLinearMap.ext_iff.1
        (LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ F)
          (f.comp (ContinuousLinearMap.inl ℝ F ℝ))) u).symm
    obtain ⟨z₀, hz₀_top⟩ := hh_prop.exists_ne_top
    have hz₀C : (A z₀ - b, (h z₀).toReal) ∈ C :=
      ⟨z₀, rfl, (EReal.coe_toReal hz₀_top (hh_prop.ne_bot z₀)).ge⟩
    have hs_le_z₀ : s ≤ ⟪ξ, A z₀ - b⟫ + α * (h z₀).toReal := by
      simpa only [hf_decomp] using hfC _ hz₀C
    have hU_test (u : F) {δ : ℝ} (hδ : 0 < δ) :
        ⟪ξ, u⟫ + α * (t - ⟪η, u⟫ - (ρ / 2) * ‖u‖ ^ 2 - δ) < s := by
      have hmem : (u, t - ⟪η, u⟫ - (ρ / 2) * ‖u‖ ^ 2 - δ) ∈ U := by
        simp only [U, mem_ofPred_eq]; linarith
      simpa only [hf_decomp] using hfU _ hmem
    have hα_pos : 0 < α := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hneg | hzero
      · have hpos_d : 0 < (s - α * t + 1) / (-α) :=
          div_pos (by linarith [show α * (t - 1) < s by simpa using hU_test 0 zero_lt_one])
            (neg_pos.2 hneg)
        have h1 := hU_test 0 hpos_d
        simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add] at h1
        have hmul_neg : α * ((s - α * t + 1) / (-α)) = -(s - α * t + 1) := by
          field_simp [hneg.ne]
        linarith [show α * (t - (s - α * t + 1) / (-α)) =
          α * t - α * ((s - α * t + 1) / (-α)) by ring]
      · rw [hzero] at hs_le_z₀ hU_test
        simp only [zero_mul, add_zero] at hs_le_z₀ hU_test
        have hs_pos : 0 < s := by simpa using hU_test 0 zero_lt_one
        by_cases hu₀ : ⟪ξ, A z₀ - b⟫ ≤ 0
        · linarith
        · push Not at hu₀
          have hbig := hU_test ((s / ⟪ξ, A z₀ - b⟫) • (A z₀ - b)) zero_lt_one
          rw [real_inner_smul_right, div_mul_cancel₀ _ hu₀.ne'] at hbig
          linarith
    let w : F := α⁻¹ • ξ
    let s' : ℝ := α⁻¹ * s
    have hw_upper (u : F) :
        ⟪w, u⟫ + (t - ⟪η, u⟫ - (ρ / 2) * ‖u‖ ^ 2) ≤ s' := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hU_test u hδ).le (inv_pos.2 hα_pos).le
      have hleft : α⁻¹ * (⟪ξ, u⟫ + α * (t - ⟪η, u⟫ - (ρ / 2) * ‖u‖ ^ 2 - δ)) =
          ⟪w, u⟫ + (t - ⟪η, u⟫ - (ρ / 2) * ‖u‖ ^ 2) - δ := by
        dsimp [w]
        rw [real_inner_smul_left]
        field_simp [hα_pos.ne']; ring
      rw [hleft] at h1
      dsimp [s']; linarith
    have hw_min : t + (1 / (2 * ρ)) * ‖w - η‖ ^ 2 ≤ s' := by
      have h1 := hw_upper (ρ⁻¹ • (w - η))
      rw [real_inner_smul_right, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 hρ).le, mul_pow] at h1
      have hsub : ⟪w, w - η⟫ - ⟪η, w - η⟫ = ‖w - η‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have h_alg :
          ρ⁻¹ * ⟪w, w - η⟫ + (t - ρ⁻¹ * ⟪η, w - η⟫ - ρ / 2 * ((ρ⁻¹) ^ 2 * ‖w - η‖ ^ 2)) =
            t + (1 / (2 * ρ)) * ‖w - η‖ ^ 2 := by
        have hlin : ρ⁻¹ * ⟪w, w - η⟫ - ρ⁻¹ * ⟪η, w - η⟫ = ρ⁻¹ * ‖w - η‖ ^ 2 := by
          rw [← mul_sub, hsub]
        have hquad : ρ / 2 * ((ρ⁻¹) ^ 2 * ‖w - η‖ ^ 2) = (1 / (2 * ρ)) * ‖w - η‖ ^ 2 := by
          field_simp [hρ.ne']
        have hhalf : ρ⁻¹ * ‖w - η‖ ^ 2 - (1 / (2 * ρ)) * ‖w - η‖ ^ 2 =
            (1 / (2 * ρ)) * ‖w - η‖ ^ 2 := by
          field_simp [hρ.ne']; ring
        linarith
      linarith
    refine le_iSup_of_le w (le_iInf fun z ↦ ?_)
    induction hz : h z with
    | bot => exact (hh_prop.ne_bot z hz).elim
    | top =>
      rw [augSionKernel, lagrangianEReal_apply, hz, EReal.top_add_coe, EReal.top_sub_coe]
      exact le_top
    | coe r =>
      have hzC : (A z - b, r) ∈ C := ⟨z, rfl, by simp [hz]⟩
      have hs_le : s' ≤ ⟪w, A z - b⟫ + r := by
        have h1 := mul_le_mul_of_nonneg_left (hfC _ hzC) (inv_pos.2 hα_pos).le
        rw [hf_decomp] at h1
        have hleft : α⁻¹ * (⟪ξ, A z - b⟫ + α * r) = ⟪w, A z - b⟫ + r := by
          dsimp [w]
          rw [real_inner_smul_left]
          field_simp [hα_pos.ne']
        rw [hleft] at h1; exact h1
      rw [augSionKernel_of_ne_top h A b ρ η (hh_prop.ne_bot z) (by simp [hz]),
        EReal.coe_le_coe_iff]
      have htoReal : (h z).toReal = r := by simp [hz]
      rw [htoReal]; linarith

private lemma iInf_augLagrangianEReal_eq_coe [CompleteSpace F] [FiniteDimensional ℝ F]
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (A : E →L[ℝ] F) (b : F)
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} (hτ : 0 < τ) (y : F) :
    (⨅ z : E, augLagrangianEReal h A b τ z y) =
      ((-(negDualLagrangeFn h A b (TauCeti.proximalMap (negDualLagrangeFn h A b) τ y)).toReal -
          ‖TauCeti.proximalMap (negDualLagrangeFn h A b) τ y - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) :
        EReal) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  let g : F → EReal := negDualLagrangeFn h A b
  have hg_conv := convex_epigraph_negDualLagrangeFn h A b
  have hg_lsc := lowerSemicontinuous_negDualLagrangeFn h A b
  rw [iInf_augLagrangianEReal_eq_iSup_dualLagrangeFn hh_prop hh_conv hh_lsc A b hτ_pos y]
  have hneg_sup :
      (⨆ w : F, (dualLagrangeFn h A b w - (((1 / (2 * (τ : ℝ))) * ‖w - y‖ ^ 2 : ℝ) : EReal))) =
        -(⨅ w : F, (g w + (((1 / (2 * (τ : ℝ))) * ‖w - y‖ ^ 2 : ℝ) : EReal))) := by
    rw [neg_iInf_ereal]
    refine iSup_congr fun w ↦ ?_
    have hdw : dualLagrangeFn h A b w = -g w := by simp [g]
    rw [hdw, sub_eq_add_neg,
      EReal.neg_add (Or.inl (hg_prop.ne_bot w)) (Or.inr (EReal.coe_ne_bot _))]
    rfl
  have hmor_inf :
      (⨅ w : F, (g w + (((1 / (2 * (τ : ℝ))) * ‖w - y‖ ^ 2 : ℝ) : EReal))) =
        ((TauCeti.moreauEnvelope g τ y : ℝ) : EReal) := by
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hg_prop hg_conv hg_lsc hτ y,
      TauCeti.moreauYosida_eq_iInf]
    refine iInf_congr fun w ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev]
    congr 2; ring
  rw [hneg_sup, hmor_inf, TauCeti.moreauEnvelope_eq_toReal_add_div hg_prop hg_conv hg_lsc hτ y,
    norm_sub_rev y (TauCeti.proximalMap g τ y), ← EReal.coe_neg]
  congr 1; ring

/-- **Proposition 4.6 (`EReal` form)**: when `F` is finite-dimensional, `h` is proper, lower
semicontinuous, and convex, `negDualLagrangeFn h A b` is proper, and `0 < τ`,
`‖y + τ • (A x - b) - proximalMap (negDualLagrangeFn h A b) τ y‖ ^ 2 / (2 * τ) +`
`⨅ z, L_τ(z, y) ≤ L_τ(x, y)` for all `(x, y) : E × F`. -/
theorem coe_div_norm_sub_proximalMap_negDual_sq_add_iInf_le [CompleteSpace F]
    [FiniteDimensional ℝ F] {h : E → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (A : E →L[ℝ] F) (b : F) (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b))
    {τ : ℝ≥0} (hτ : 0 < τ) (x : E) (y : F) :
    (((‖y + (τ : ℝ) • (A x - b) -
          TauCeti.proximalMap (negDualLagrangeFn h A b) τ y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) +
        ⨅ z : E, augLagrangianEReal h A b τ z y) ≤
      augLagrangianEReal h A b τ x y := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  let g : F → EReal := negDualLagrangeFn h A b
  have hg_conv := convex_epigraph_negDualLagrangeFn h A b
  have hg_lsc := lowerSemicontinuous_negDualLagrangeFn h A b
  let p : F := y + (τ : ℝ) • (A x - b)
  let yProx : F := TauCeti.proximalMap g τ y
  let η : F := yProx + y - p
  have hyProx_top : g yProx ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hg_prop hg_conv hg_lsc hτ y
  have hyProx_bot : g yProx ≠ ⊥ := hg_prop.ne_bot yProx
  have hd_yProx : dualLagrangeFn h A b yProx = ((-(g yProx).toReal : ℝ) : EReal) := by
    have hg_eq : g yProx = ((g yProx).toReal : EReal) :=
      (EReal.coe_toReal hyProx_top hyProx_bot).symm
    have hd_eq : dualLagrangeFn h A b yProx = -g yProx := by simp [g]
    rw [hd_eq]; conv_lhs => rw [hg_eq]
    rw [← EReal.coe_neg]
  rcases eq_or_ne (augLagrangianEReal h A b τ x y) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hx_top : h x ≠ ⊤ := fun hx ↦ hne_top (by
    rw [augLagrangianEReal_apply, lagrangianEReal_apply, hx, EReal.top_add_coe, EReal.top_add_coe])
  have hx_bot : h x ≠ ⊥ := hh_prop.ne_bot x
  have hlag_xy : augLagrangianEReal h A b τ x y =
      (((h x).toReal + ⟪y, A x - b⟫ + ((τ : ℝ) / 2) * ‖A x - b‖ ^ 2 : ℝ) : EReal) := by
    have hx_eq : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    conv_lhs => rw [augLagrangianEReal_apply, lagrangianEReal_apply, hx_eq]
    rw [← EReal.coe_add, ← EReal.coe_add]
  have hlag_xη : augLagrangianEReal h A b τ x η =
      (((h x).toReal + ⟪η, A x - b⟫ + ((τ : ℝ) / 2) * ‖A x - b‖ ^ 2 : ℝ) : EReal) := by
    have hx_eq : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    conv_lhs => rw [augLagrangianEReal_apply, lagrangianEReal_apply, hx_eq]
    rw [← EReal.coe_add, ← EReal.coe_add]
  have hchain :
      ((-(g yProx).toReal - (1 / (2 * (τ : ℝ))) * ‖yProx - η‖ ^ 2 : ℝ) : EReal) ≤
        augLagrangianEReal h A b τ x η := by
    calc ((-(g yProx).toReal - (1 / (2 * (τ : ℝ))) * ‖yProx - η‖ ^ 2 : ℝ) : EReal)
        = dualLagrangeFn h A b yProx -
            (((1 / (2 * (τ : ℝ))) * ‖yProx - η‖ ^ 2 : ℝ) : EReal) := by
          rw [hd_yProx, ← EReal.coe_sub]
      _ ≤ ⨆ w : F,
            (dualLagrangeFn h A b w - (((1 / (2 * (τ : ℝ))) * ‖w - η‖ ^ 2 : ℝ) : EReal)) :=
          le_iSup (fun w : F ↦
            dualLagrangeFn h A b w - (((1 / (2 * (τ : ℝ))) * ‖w - η‖ ^ 2 : ℝ) : EReal)) yProx
      _ = ⨅ z : E, augLagrangianEReal h A b τ z η :=
          (iInf_augLagrangianEReal_eq_iSup_dualLagrangeFn hh_prop hh_conv hh_lsc A b hτ_pos η).symm
      _ ≤ augLagrangianEReal h A b τ x η := iInf_le _ x
  rw [hlag_xη, EReal.coe_le_coe_iff] at hchain
  rw [iInf_augLagrangianEReal_eq_coe hh_prop hh_conv hh_lsc A b hg_prop hτ y, hlag_xy,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hη_sub_y : η - y = yProx - p := by dsimp [η]; abel
  have hyProx_sub_η : yProx - η = p - y := by dsimp [η]; abel
  have hinner_eq : ⟪η, A x - b⟫ = ⟪y, A x - b⟫ + (τ : ℝ)⁻¹ * ⟪p - y, yProx - p⟫ := by
    have hpy : p - y = (τ : ℝ) • (A x - b) := by dsimp [p]; abel
    have h1 : ⟪η, A x - b⟫ = ⟪y, A x - b⟫ + ⟪yProx - p, A x - b⟫ := by
      rw [← inner_add_left, ← hη_sub_y, add_sub_cancel]
    have h2 : ⟪p - y, yProx - p⟫ = (τ : ℝ) * ⟪yProx - p, A x - b⟫ := by
      rw [hpy, real_inner_smul_left, real_inner_comm]
    rw [h1, h2, inv_mul_cancel_left₀ hτ_pos.ne']
  have hnorm_id :
      ‖yProx - y‖ ^ 2 - ‖p - y‖ ^ 2 - 2 * ⟪p - y, yProx - p⟫ = ‖p - yProx‖ ^ 2 := by
    have hsplit : yProx - y = (p - y) + (yProx - p) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev p yProx]; ring
  rw [hyProx_sub_η, hinner_eq] at hchain
  have hmul := mul_le_mul_of_nonneg_left hchain (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
  have hsimp1 : 2 * (τ : ℝ) * (-(g yProx).toReal - 1 / (2 * (τ : ℝ)) * ‖p - y‖ ^ 2) =
      -(2 * (τ : ℝ) * (g yProx).toReal) - ‖p - y‖ ^ 2 := by
    field_simp [hτ_pos.ne']
  have hsimp2 :
      2 * (τ : ℝ) * ((h x).toReal + (⟪y, A x - b⟫ + (τ : ℝ)⁻¹ * ⟪p - y, yProx - p⟫) +
        (τ : ℝ) / 2 * ‖A x - b‖ ^ 2) =
      2 * (τ : ℝ) * ((h x).toReal + ⟪y, A x - b⟫ + (τ : ℝ) / 2 * ‖A x - b‖ ^ 2) +
        2 * ⟪p - y, yProx - p⟫ := by
    field_simp [hτ_pos.ne']; ring
  rw [hsimp1, hsimp2] at hmul
  have hlhs_s :
      2 * (τ : ℝ) *
        (‖p - yProx‖ ^ 2 / (2 * (τ : ℝ)) + (-(g yProx).toReal - ‖yProx - y‖ ^ 2 / (2 * (τ : ℝ)))) =
      ‖p - yProx‖ ^ 2 - 2 * (τ : ℝ) * (g yProx).toReal - ‖yProx - y‖ ^ 2 := by
    field_simp [hτ_pos.ne']; ring
  exact le_of_mul_le_mul_left (by rw [hlhs_s]; linarith [hnorm_id]) (by positivity)

/-- **Proposition 4.6 (real-valued suboptimality form)**: whenever
`augLagrangianEReal h A b τ x y ≤ (⨅ z, augLagrangianEReal h A b τ z y) + (r : EReal)` for `r : ℝ`,
`‖y + τ • (A x - b) - proximalMap (negDualLagrangeFn h A b) τ y‖ ^ 2 / (2 * τ) ≤ r`. -/
theorem div_norm_sub_proximalMap_negDual_sq_le [CompleteSpace F] [FiniteDimensional ℝ F]
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (A : E →L[ℝ] F) (b : F)
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} (hτ : 0 < τ)
    {x : E} {y : F} {r : ℝ}
    (hsub : augLagrangianEReal h A b τ x y ≤
      (⨅ z : E, augLagrangianEReal h A b τ z y) + (r : EReal)) :
    ‖y + (τ : ℝ) • (A x - b) - TauCeti.proximalMap (negDualLagrangeFn h A b) τ y‖ ^ 2 /
        (2 * (τ : ℝ)) ≤ r := by
  have hbound := coe_div_norm_sub_proximalMap_negDual_sq_add_iInf_le hh_prop hh_conv hh_lsc A b
    hg_prop hτ x y
  have hchain := hbound.trans hsub
  rw [iInf_augLagrangianEReal_eq_coe hh_prop hh_conv hh_lsc A b hg_prop hτ y, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hchain
  linarith

end MinimaxAndProximalBound

/-! ### Algorithm 3 (`GIALM`) and finite backtracking termination (Remark 4.7) -/

section GIALMAlgorithm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Step-acceptance condition of `GIALM` at dual iterate `y_k` with current error tolerance `ε_k`,
reduction factor `θ`, scaling factor `μ`, and proximal penalty `τ`:
`L_τ(x_{k+1}, y_k) ≤ inf_x L_τ(x, y_k) + τ * θ ^ (2 * i_k) * ε_k ^ 2 / 2` and
`μ * (θ ^ i_k * ε_k) < ‖b - A x_{k+1}‖`. -/
def IsGIALMStepAccept (h : E → EReal) (A : E →L[ℝ] F) (b : F) (τ : ℝ≥0)
    (θ μ ε_k : ℝ) (y_k : F) (x_next : E) (i_k : ℕ) : Prop :=
  augLagrangianEReal h A b τ x_next y_k ≤
      (⨅ x : E, augLagrangianEReal h A b τ x y_k) +
        (((τ : ℝ) * θ ^ (2 * i_k) * ε_k ^ 2 / 2 : ℝ) : EReal) ∧
    μ * (θ ^ i_k * ε_k) < ‖b - A x_next‖

/-- Definitional unfolding of `IsGIALMStepAccept`. -/
theorem isGIALMStepAccept_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (τ : ℝ≥0)
    (θ μ ε_k : ℝ) (y_k : F) (x_next : E) (i_k : ℕ) :
    IsGIALMStepAccept h A b τ θ μ ε_k y_k x_next i_k =
      (augLagrangianEReal h A b τ x_next y_k ≤
          (⨅ x : E, augLagrangianEReal h A b τ x y_k) +
            (((τ : ℝ) * θ ^ (2 * i_k) * ε_k ^ 2 / 2 : ℝ) : EReal) ∧
        μ * (θ ^ i_k * ε_k) < ‖b - A x_next‖) := rfl

@[simp, grind =]
theorem isGIALMStepAccept_iff {h : E → EReal} {A : E →L[ℝ] F} {b : F} {τ : ℝ≥0}
    {θ μ ε_k : ℝ} {y_k : F} {x_next : E} {i_k : ℕ} :
    IsGIALMStepAccept h A b τ θ μ ε_k y_k x_next i_k ↔
      augLagrangianEReal h A b τ x_next y_k ≤
          (⨅ x : E, augLagrangianEReal h A b τ x y_k) +
            (((τ : ℝ) * θ ^ (2 * i_k) * ε_k ^ 2 / 2 : ℝ) : EReal) ∧
        μ * (θ ^ i_k * ε_k) < ‖b - A x_next‖ := Iff.rfl

/-- An iterative trajectory `(x, y, ε, iSeq)` generated by Algorithm 3 (`GIALM`) with proximal
parameter `0 < τ`, error reduction factor `θ ∈ (0, 1)`, and scaling factor `2 < μ`. -/
def IsGIALMSequence (h : E → EReal) (A : E →L[ℝ] F) (b : F) (τ : ℝ≥0) (θ μ : ℝ)
    (x : ℕ → E) (y : ℕ → F) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ) : Prop :=
  0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 2 < μ ∧
    ∀ k : ℕ, IsGIALMStepAccept h A b τ θ μ (ε k) (y k) (x (k + 1)) (iSeq k) ∧
      y (k + 1) = y k + (τ : ℝ) • (A (x (k + 1)) - b) ∧
      ε (k + 1) = θ ^ iSeq k * ε k

/-- Definitional unfolding of `IsGIALMSequence`. -/
theorem isGIALMSequence_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) (τ : ℝ≥0) (θ μ : ℝ)
    (x : ℕ → E) (y : ℕ → F) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ) :
    IsGIALMSequence h A b τ θ μ x y ε iSeq =
      (0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 2 < μ ∧
        ∀ k : ℕ, IsGIALMStepAccept h A b τ θ μ (ε k) (y k) (x (k + 1)) (iSeq k) ∧
          y (k + 1) = y k + (τ : ℝ) • (A (x (k + 1)) - b) ∧
          ε (k + 1) = θ ^ iSeq k * ε k) := rfl

@[simp, grind =]
theorem isGIALMSequence_iff {h : E → EReal} {A : E →L[ℝ] F} {b : F} {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} :
    IsGIALMSequence h A b τ θ μ x y ε iSeq ↔
      0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 2 < μ ∧
        ∀ k : ℕ, IsGIALMStepAccept h A b τ θ μ (ε k) (y k) (x (k + 1)) (iSeq k) ∧
          y (k + 1) = y k + (τ : ℝ) • (A (x (k + 1)) - b) ∧
          ε (k + 1) = θ ^ iSeq k * ε k := Iff.rfl

/-- Strict positivity of `ε k` along an `IsGIALMSequence` initialized with `0 < ε 0`. -/
theorem IsGIALMSequence.error_pos {h : E → EReal} {A : E →L[ℝ] F} {b : F} {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 < ε 0) (k : ℕ) : 0 < ε k := by
  induction k with
  | zero => exact hε₀
  | succ k ih => rw [(hgialm.2.2.2 k).2.2]; exact mul_pos (pow_pos hgialm.2.1.1 (iSeq k)) ih

/-- Nonnegativity of `ε k` along an `IsGIALMSequence` initialized with `0 ≤ ε 0`. -/
theorem IsGIALMSequence.error_nonneg {h : E → EReal} {A : E →L[ℝ] F} {b : F} {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0) (k : ℕ) : 0 ≤ ε k := by
  induction k with
  | zero => exact hε₀
  | succ k ih => rw [(hgialm.2.2.2 k).2.2]; exact mul_nonneg (pow_nonneg hgialm.2.1.1.le _) ih

/-- Monotonicity `Antitone ε` along an `IsGIALMSequence` initialized with `0 ≤ ε 0`. -/
theorem IsGIALMSequence.antitone_error {h : E → EReal} {A : E →L[ℝ] F} {b : F} {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0) : Antitone ε :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [(hgialm.2.2.2 k).2.2]
    exact mul_le_of_le_one_left (hgialm.error_nonneg hε₀ k)
      (pow_le_one₀ hgialm.2.1.1.le hgialm.2.1.2.le)

/-- **Remark 4.7 (finite termination of the inner backtracking loop)**: if `F` is
finite-dimensional, `h` is proper, lower semicontinuous, and convex, `negDualLagrangeFn h A b` is
proper, `0 < τ`, `θ ∈ (0, 1)`, `y_k` is not a dual solution (`¬ DualConstrainedMax h A b y_k`), and
`xTrial : ℕ → E` supplies `(τ * θ ^ (2 * i) * ε_k ^ 2 / 2)`-approximate augmented-Lagrangian
minimizers for all `i : ℕ`, then `IsGIALMStepAccept` holds at some finite exponent `i`. -/
theorem exists_isGIALMStepAccept_of_not_dualConstrainedMax [CompleteSpace F] [FiniteDimensional ℝ F]
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} (hτ : 0 < τ)
    {θ μ ε_k : ℝ} (hθ : θ ∈ Set.Ioo 0 1) {y_k : F} (hy : ¬ DualConstrainedMax h A b y_k)
    {xTrial : ℕ → E}
    (htrial : ∀ i : ℕ, augLagrangianEReal h A b τ (xTrial i) y_k ≤
      (⨅ x : E, augLagrangianEReal h A b τ x y_k) +
        (((τ : ℝ) * θ ^ (2 * i) * ε_k ^ 2 / 2 : ℝ) : EReal)) :
    ∃ i : ℕ, IsGIALMStepAccept h A b τ θ μ ε_k y_k (xTrial i) i := by
  by_contra hnone; push Not at hnone
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hθ_pos : 0 < θ := hθ.1
  have hrej : ∀ i : ℕ, ‖b - A (xTrial i)‖ ≤ μ * (θ ^ i * ε_k) := fun i ↦ by
    have hi := hnone i; rw [isGIALMStepAccept_iff, not_and, not_lt] at hi; exact hi (htrial i)
  have hres_zero : Tendsto (fun i : ℕ ↦ ‖b - A (xTrial i)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul (abs (μ * ε_k)))
    calc ‖b - A (xTrial i)‖ ≤ μ * (θ ^ i * ε_k) := hrej i
      _ = (μ * ε_k) * θ ^ i := by ring
      _ ≤ abs (μ * ε_k) * θ ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hθ_pos.le i)
      _ = |μ| * |ε_k| * θ ^ i := by rw [abs_mul]
  let yProx : F := TauCeti.proximalMap (negDualLagrangeFn h A b) τ y_k
  have hprox_bound : ∀ i : ℕ,
      ‖y_k + (τ : ℝ) • (A (xTrial i) - b) - yProx‖ ≤ (τ : ℝ) * |ε_k| * θ ^ i := fun i ↦ by
    have hdiv := div_norm_sub_proximalMap_negDual_sq_le hh_prop hh_conv hh_lsc A b hg_prop hτ
      (htrial i)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
    have hsimp1 : 2 * (τ : ℝ) *
        (‖y_k + (τ : ℝ) • (A (xTrial i) - b) - yProx‖ ^ 2 / (2 * (τ : ℝ))) =
        ‖y_k + (τ : ℝ) • (A (xTrial i) - b) - yProx‖ ^ 2 := by field_simp [hτ_pos.ne']
    have hsimp2 : 2 * (τ : ℝ) * ((τ : ℝ) * θ ^ (2 * i) * ε_k ^ 2 / 2) =
        ((τ : ℝ) * |ε_k| * θ ^ i) ^ 2 := by
      calc 2 * (τ : ℝ) * ((τ : ℝ) * θ ^ (2 * i) * ε_k ^ 2 / 2)
          = (τ : ℝ) ^ 2 * ε_k ^ 2 * (θ ^ i) ^ 2 := by rw [pow_mul']; ring
        _ = ((τ : ℝ) * |ε_k| * θ ^ i) ^ 2 := by rw [← sq_abs ε_k]; ring
    rw [hsimp1, hsimp2] at hmul
    exact (abs_le_of_sq_le_sq' hmul (by positivity)).2
  have hlim1 : Tendsto (fun i : ℕ ↦ y_k + (τ : ℝ) • (A (xTrial i) - b)) atTop (𝓝 yProx) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hprox_bound
      (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul ((τ : ℝ) * abs ε_k))
  have hlim2 : Tendsto (fun i : ℕ ↦ y_k + (τ : ℝ) • (A (xTrial i) - b)) atTop (𝓝 y_k) := by
    have hdiff_zero : Tendsto (fun i : ℕ ↦ A (xTrial i) - b) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using hres_zero
    simpa using tendsto_const_nhds.add (hdiff_zero.const_smul (τ : ℝ))
  exact hy ((dualConstrainedMax_iff_proximalMap_negDual_eq_self hg_prop hτ y_k).2
    (tendsto_nhds_unique hlim1 hlim2))

end GIALMAlgorithm

/-! ### Reduction to `IGD` and global primal–dual convergence of `GIALM` (Theorem 4.8) -/

section GIALMConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

/-- **Reduction of `GIALM` to `IGD` on the dual Moreau envelope**: every `IsGIALMSequence` with
`0 ≤ ε 0` induces an `IsIGDSequence` on `TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ` with
Lipschitz constant `L = (τ : ℝ)⁻¹`, dual iterates `y`, approximate gradients
`gSeq k = -(A (x (k + 1)) - b)`, and error tolerances `ε`. -/
theorem IsGIALMSequence.toIsIGDSequence_moreauEnvelope
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0) :
    IsIGDSequence (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) (τ : ℝ)⁻¹ θ μ y
      (fun k ↦ -(A (x (k + 1)) - b)) ε iSeq := by
  have hτ : 0 < τ := hgialm.1
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hg_conv := convex_epigraph_negDualLagrangeFn h A b
  have hg_lsc := lowerSemicontinuous_negDualLagrangeFn h A b
  refine ⟨inv_pos.2 hτ_pos, hgialm.2.1, one_lt_two.trans hgialm.2.2.1, fun k ↦ ?_⟩
  obtain ⟨hacc_k, hy_succ, hε_succ⟩ := hgialm.2.2.2 k
  refine ⟨⟨?_, ?_⟩, ?_, hε_succ⟩
  · have hdiv := div_norm_sub_proximalMap_negDual_sq_le hh_prop hh_conv hh_lsc A b hg_prop hτ
      hacc_k.1
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
    have hsimp1 : 2 * (τ : ℝ) *
        (‖y k + (τ : ℝ) • (A (x (k + 1)) - b) -
            TauCeti.proximalMap (negDualLagrangeFn h A b) τ (y k)‖ ^ 2 / (2 * (τ : ℝ))) =
        ‖y k + (τ : ℝ) • (A (x (k + 1)) - b) -
            TauCeti.proximalMap (negDualLagrangeFn h A b) τ (y k)‖ ^ 2 := by
      field_simp [hτ_pos.ne']
    have hsimp2 : 2 * (τ : ℝ) * ((τ : ℝ) * θ ^ (2 * iSeq k) * ε k ^ 2 / 2) =
        ((τ : ℝ) * (θ ^ iSeq k * ε k)) ^ 2 := by
      rw [pow_mul']; ring
    rw [hsimp1, hsimp2] at hmul
    have hnorm_le :
        ‖y k + (τ : ℝ) • (A (x (k + 1)) - b) -
            TauCeti.proximalMap (negDualLagrangeFn h A b) τ (y k)‖ ≤
          (τ : ℝ) * (θ ^ iSeq k * ε k) :=
      (abs_le_of_sq_le_sq' hmul
        (mul_nonneg hτ_pos.le (mul_nonneg (pow_nonneg hgialm.2.1.1.le _)
          (hgialm.error_nonneg hε₀ k)))).2
    rw [TauCeti.gradient_moreauEnvelope hg_prop hg_conv hg_lsc hτ (y k)]
    have hvec :
        -(A (x (k + 1)) - b) -
            (τ : ℝ)⁻¹ • (y k - TauCeti.proximalMap (negDualLagrangeFn h A b) τ (y k)) =
          (τ : ℝ)⁻¹ •
            (TauCeti.proximalMap (negDualLagrangeFn h A b) τ (y k) -
              (y k + (τ : ℝ) • (A (x (k + 1)) - b))) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hτ_pos.ne']; module
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hnorm_le (inv_pos.2 hτ_pos).le).trans_eq
      (inv_mul_cancel_left₀ hτ_pos.ne' (θ ^ iSeq k * ε k))
  · rw [norm_neg, norm_sub_rev]
    exact hacc_k.2
  · rw [hy_succ, inv_inv, smul_neg, sub_neg_eq_add]

omit [FiniteDimensional ℝ F] in
private lemma differentiable_and_lipschitz_moreauEnvelope_negDual {h : E → EReal} {A : E →L[ℝ] F}
    {b : F} (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} (hτ : 0 < τ) :
    Differentiable ℝ (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) ∧
      ∀ u v : F,
        ‖∇ (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) u -
            ∇ (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) v‖ ≤
          (τ : ℝ)⁻¹ * ‖u - v‖ := by
  have hg_conv := convex_epigraph_negDualLagrangeFn h A b
  have hg_lsc := lowerSemicontinuous_negDualLagrangeFn h A b
  refine ⟨TauCeti.differentiable_moreauEnvelope hg_prop hg_conv hg_lsc hτ, fun u v ↦ ?_⟩
  have hlip :=
    (TauCeti.lipschitzWith_gradient_moreauEnvelope hg_prop hg_conv hg_lsc hτ).dist_le_mul u v
  simpa only [dist_eq_norm, NNReal.coe_inv] using hlip

/-- **Theorem 4.8 (global convergence dichotomy for `GIALM`)**: under the standing convexity and
properness hypotheses on `(P)` and `(D)`, along any `IsGIALMSequence` with `0 ≤ ε 0`, either
`‖y k‖ → ∞`, or:
1. `ε_k ↓ 0`, `A x^{k+1} - b → 0`, and every cluster point of `y` solves `(D)`;
2. if `y` is bounded (and `(P)` is feasible), every cluster point of `x` solves `(P)`;
3. at any cluster point `yBar` of `y` where `TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ`
   satisfies `HasAbsilKLAt`, `y k → yBar`;
4. at any cluster point `yBar` of `y` where `TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ`
   satisfies `HasAbsilKLPowerAt _ yBar M q` (`0 < M`, `q ∈ (0, 1)`), `y` converges R-linearly to
   `yBar` for `q ∈ (0, 1 / 2]` and at rate `O(k ^ (-((1 - q) / (2 * q - 1))))` for `q ∈ (1 / 2, 1)`.
-/
theorem gialm_convergence_dichotomy
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0) :
    Tendsto (fun k ↦ ‖y k‖) Filter.atTop Filter.atTop ∨
      ((Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0)) ∧
       Tendsto (fun k ↦ A (x (k + 1)) - b) Filter.atTop (𝓝 0) ∧
       (∀ yBar : F, MapClusterPt yBar Filter.atTop y → DualConstrainedMax h A b yBar) ∧
       (Bornology.IsBounded (Set.range y) → (∃ x₀ : E, A x₀ = b ∧ h x₀ ≠ ⊤) →
         ∀ xBar : E, MapClusterPt xBar Filter.atTop x → PrimalConstrainedMin h A b xBar) ∧
       (∀ yBar : F, MapClusterPt yBar Filter.atTop y →
         HasAbsilKLAt (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) yBar →
           Tendsto y Filter.atTop (𝓝 yBar)) ∧
       (∀ (yBar : F) (M q : ℝ), MapClusterPt yBar Filter.atTop y → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) yBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo y yBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             (fun k : ℕ ↦ ‖y k - yBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))))) := by
  have hτ : 0 < τ := hgialm.1
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hg_conv := convex_epigraph_negDualLagrangeFn h A b
  have hg_lsc := lowerSemicontinuous_negDualLagrangeFn h A b
  obtain ⟨hf_diff, hf_lip⟩ := differentiable_and_lipschitz_moreauEnvelope_negDual hg_prop hτ
  have higd := hgialm.toIsIGDSequence_moreauEnvelope hh_prop hh_conv hh_lsc hg_prop hε₀
  rcases igd_convergence_dichotomy hf_diff hf_lip higd hgialm.2.2.1 with
    hdiv | ⟨⟨_, hε_zero⟩, ⟨hgrad_zero, hgseq_zero⟩, hkl_conv, hkl_rates⟩
  · exact Or.inl hdiv
  · right
    have hres_zero : Tendsto (fun k ↦ A (x (k + 1)) - b) Filter.atTop (𝓝 0) := by
      simpa using hgseq_zero.neg
    have hdual_max :
        ∀ yBar : F, MapClusterPt yBar Filter.atTop y → DualConstrainedMax h A b yBar := by
      intro yBar hyBar
      have hstat :=
        isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hf_lip hyBar hgrad_zero
      rw [isStationaryPoint_iff, TauCeti.gradient_moreauEnvelope hg_prop hg_conv hg_lsc hτ yBar,
        smul_eq_zero, inv_eq_zero] at hstat
      have hprox_eq : TauCeti.proximalMap (negDualLagrangeFn h A b) τ yBar = yBar :=
        sub_eq_zero.1 (hstat.resolve_left hτ_pos.ne') |>.symm
      exact (dualConstrainedMax_iff_proximalMap_negDual_eq_self hg_prop hτ yBar).2 hprox_eq
    refine ⟨⟨hgialm.antitone_error hε₀, hε_zero⟩, hres_zero, hdual_max, ?_, hkl_conv,
      fun yBar M q hyBar hM hq hKL ↦ ⟨fun hq₁ ↦ (hkl_rates yBar M q hyBar hM hq hKL).1 hq₁ |>.1,
        fun hq₂ ↦ (hkl_rates yBar M q hyBar hM hq hKL).2 hq₂ |>.1⟩⟩
    intro hbdd_y ⟨x₀, hx₀A, hx₀_top⟩ xBar hxBar
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxBar.tendsto_subseq
    have hfeas_xBar : A xBar = b := by
      have hres_sub : Tendsto (fun j ↦ A (x (φ (j + 1))) - b) atTop (𝓝 0) := by
        have hshift : Tendsto (fun j ↦ A (x ((φ (j + 1) - 1) + 1)) - b) atTop (𝓝 0) := by
          refine hres_zero.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun j hj ↦ ?_⟩)
          have h1 : N + 1 ≤ φ (j + 1) :=
            (Nat.add_le_add_right hj 1).trans (hφ_mono.id_le (j + 1))
          omega
        refine hshift.congr fun j ↦ ?_
        have hpos : 1 ≤ φ (j + 1) :=
          (Nat.succ_le_succ (Nat.zero_le j)).trans (hφ_mono.id_le (j + 1))
        rw [Nat.sub_add_cancel hpos]
      have hcont_sub : Tendsto (fun j ↦ A (x (φ (j + 1))) - b) atTop (𝓝 (A xBar - b)) :=
        ((A.continuous.tendsto xBar).sub tendsto_const_nhds).comp
          (hφ_lim.comp (tendsto_add_atTop_nat 1))
      exact sub_eq_zero.1 (tendsto_nhds_unique hcont_sub hres_sub)
    have hmin_xBar : ∀ xStar : E, A xStar = b → h xBar ≤ h xStar := by
      intro xStar hxStarA
      rcases eq_or_ne (h xStar) ⊤ with hxStar_top | hxStar_top
      · rw [hxStar_top]; exact le_top
      have hxStar_bot : h xStar ≠ ⊥ := hh_prop.ne_bot xStar
      obtain ⟨B, hB⟩ := hbdd_y.exists_norm_le
      have hy_bound : ∀ k : ℕ, ‖y k‖ ≤ B := fun k ↦ hB (y k) (mem_range_self k)
      let pen : ℕ → ℝ := fun k ↦
        ⟪y k, A (x (k + 1)) - b⟫ + ((τ : ℝ) / 2) * ‖A (x (k + 1)) - b‖ ^ 2
      have hpen_zero : Tendsto pen atTop (𝓝 0) := by
        have hinner_zero : Tendsto (fun k ↦ ⟪y k, A (x (k + 1)) - b⟫) atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa using (hres_zero.norm).const_mul (max B 0))
          rw [sub_zero, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hy_bound k).trans (le_max_left B 0)) (norm_nonneg _))
        have hsq_zero : Tendsto (fun k ↦ ((τ : ℝ) / 2) * ‖A (x (k + 1)) - b‖ ^ 2) atTop (𝓝 0) := by
          simpa using ((hres_zero.norm.pow 2).const_mul ((τ : ℝ) / 2))
        simpa [pen] using hinner_zero.add hsq_zero
      have hstep_real : ∀ k : ℕ,
          h (x (k + 1)) ≤
            (((h xStar).toReal + ((τ : ℝ) / 2) * ε (k + 1) ^ 2 - pen k : ℝ) : EReal) := by
        intro k
        obtain ⟨hacc_k, _, hε_succ⟩ := hgialm.2.2.2 k
        have hle1 : augLagrangianEReal h A b τ (x (k + 1)) (y k) ≤
            augLagrangianEReal h A b τ xStar (y k) + (((τ : ℝ) / 2) * ε (k + 1) ^ 2 : ℝ) := by
          refine hacc_k.1.trans ?_
          have hinf_le : (⨅ z : E, augLagrangianEReal h A b τ z (y k)) ≤
              augLagrangianEReal h A b τ xStar (y k) := iInf_le _ xStar
          have herr_eq : (τ : ℝ) * θ ^ (2 * iSeq k) * ε k ^ 2 / 2 =
              ((τ : ℝ) / 2) * ε (k + 1) ^ 2 := by
            rw [hε_succ, pow_mul']; ring
          rw [herr_eq]
          exact add_le_add_left hinf_le _
        have hstar_eq : augLagrangianEReal h A b τ xStar (y k) = ((h xStar).toReal : EReal) := by
          rw [augLagrangianEReal_apply, lagrangianEReal_apply, hxStarA, sub_self,
            inner_zero_right, norm_zero, ← EReal.coe_toReal hxStar_top hxStar_bot]
          simp
        rw [hstar_eq, ← EReal.coe_add] at hle1
        have hxk_top : h (x (k + 1)) ≠ ⊤ := fun htop ↦ by
          simp only [augLagrangianEReal_apply, lagrangianEReal_apply, htop,
            EReal.top_add_coe] at hle1
          exact not_le_of_gt (EReal.coe_lt_top _) hle1
        have hxk_eq : h (x (k + 1)) = ((h (x (k + 1))).toReal : EReal) :=
          (EReal.coe_toReal hxk_top (hh_prop.ne_bot _)).symm
        rw [augLagrangianEReal_apply, lagrangianEReal_apply, hxk_eq, ← EReal.coe_add,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hle1
        rw [hxk_eq, EReal.coe_le_coe_iff]
        dsimp [pen]; linarith
      let idx : ℕ → ℕ := fun j ↦ φ (j + 1) - 1
      have hidx_succ : ∀ j : ℕ, idx j + 1 = φ (j + 1) := fun j ↦
        Nat.sub_add_cancel ((Nat.succ_le_succ (Nat.zero_le j)).trans (hφ_mono.id_le (j + 1)))
      have hidx_tendsto : Tendsto idx atTop atTop := by
        refine tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun j hj ↦ ?_⟩
        have h1 : N + 1 ≤ φ (j + 1) :=
          (Nat.add_le_add_right hj 1).trans (hφ_mono.id_le (j + 1))
        dsimp [idx]; omega
      have hupper_lim :
          Tendsto (fun j : ℕ ↦
            (((h xStar).toReal + ((τ : ℝ) / 2) * ε (idx j + 1) ^ 2 - pen (idx j) : ℝ) : EReal))
            atTop (𝓝 (h xStar)) := by
        rw [← EReal.coe_toReal hxStar_top hxStar_bot]
        refine EReal.tendsto_coe.2 ?_
        have hε_idx : Tendsto (fun j ↦ ε (idx j + 1)) atTop (𝓝 0) :=
          (hε_zero.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).congr
            fun j ↦ by dsimp only [Function.comp_apply]; rw [← hidx_succ j]
        have hε_sub : Tendsto (fun j ↦ ((τ : ℝ) / 2) * ε (idx j + 1) ^ 2) atTop (𝓝 0) := by
          simpa using ((hε_idx.pow 2).const_mul ((τ : ℝ) / 2))
        simpa using (tendsto_const_nhds.add hε_sub).sub (hpen_zero.comp hidx_tendsto)
      have hlsc_comp : h xBar ≤ liminf (fun j ↦ h (x (φ (j + 1)))) atTop := by
        rw [lowerSemicontinuous_iff_isOpen_preimage] at hh_lsc
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        have hmem : ∀ᶠ j in atTop, x (φ (j + 1)) ∈ h ⁻¹' Ioi c :=
          (hφ_lim.comp (tendsto_add_atTop_nat 1)).eventually ((hh_lsc c).mem_nhds hc)
        exact le_liminf_of_le (by isBoundedDefault) (hmem.mono fun j hj ↦ hj.out.le)
      refine hlsc_comp.trans ((liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)).trans_eq
        hupper_lim.liminf_eq)
      rw [← hidx_succ j]
      exact hstep_real (idx j)
    exact ⟨hfeas_xBar, ne_top_of_le_ne_top hx₀_top (hmin_xBar x₀ hx₀A), hmin_xBar⟩

/-- **Theorem 4.8(i) (dual accumulation points and residual convergence)**: if `‖y k‖` does not
diverge to `∞`, then `ε_k ↓ 0`, `A x^{k+1} - b → 0`, and every cluster point `yBar` of `y` solves
`(D)`. -/
theorem gialm_dual_isMaxOn_of_mapClusterPt
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {yBar : F}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0)
    (hyBar : MapClusterPt yBar Filter.atTop y) :
    DualConstrainedMax h A b yBar ∧ Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto (fun k ↦ A (x (k + 1)) - b) Filter.atTop (𝓝 0) := by
  obtain ⟨⟨hanti, hε⟩, hres, hdual, _, _, _⟩ :=
    (gialm_convergence_dichotomy hh_prop hh_conv hh_lsc hg_prop hgialm hε₀).resolve_left
      (not_tendsto_norm_atTop_of_mapClusterPt hyBar)
  exact ⟨hdual yBar hyBar, hanti, hε, hres⟩

/-- **Theorem 4.8(i) (primal accumulation points under bounded dual multipliers)**: if `(P)` is
feasible and `Set.range y` is bounded, then every cluster point `xBar` of `x` solves `(P)`. -/
theorem gialm_primal_min_of_bounded_of_mapClusterPt
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {xBar : E}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0)
    (hbdd_y : Bornology.IsBounded (Set.range y)) (hfeas : ∃ x₀ : E, A x₀ = b ∧ h x₀ ≠ ⊤)
    (hxBar : MapClusterPt xBar Filter.atTop x) :
    PrimalConstrainedMin h A b xBar := by
  have hnot_div : ¬ Tendsto (fun k ↦ ‖y k‖) Filter.atTop Filter.atTop := by
    obtain ⟨B, hB⟩ := hbdd_y.exists_norm_le
    intro hdiv
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.1 hdiv (B + 1)).exists
    linarith [hB (y k) (mem_range_self k)]
  obtain ⟨_, _, _, hprim, _, _⟩ :=
    (gialm_convergence_dichotomy hh_prop hh_conv hh_lsc hg_prop hgialm hε₀).resolve_left hnot_div
  exact hprim hbdd_y hfeas xBar hxBar

/-- **Theorem 4.8(ii) (global dual convergence under the KL property)**: if
`TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ` satisfies `HasAbsilKLAt` at a cluster point
`yBar` of `y`, then `y k → yBar` as `k → ∞`. -/
theorem gialm_tendsto_of_hasAbsilKLAt
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {yBar : F}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0)
    (hyBar : MapClusterPt yBar Filter.atTop y)
    (hKL : HasAbsilKLAt (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) yBar) :
    Tendsto y Filter.atTop (𝓝 yBar) :=
  ((gialm_convergence_dichotomy hh_prop hh_conv hh_lsc hg_prop hgialm hε₀).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hyBar)).2.2.2.2.1 yBar hyBar hKL

/-- **Theorem 4.8(iii) (dual convergence rates under power-law KL profiles)**: if
`TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ` satisfies `HasAbsilKLPowerAt _ yBar M q`
(`0 < M`, `q ∈ (0, 1)`) at a cluster point `yBar` of `y`, then `y` converges R-linearly to `yBar`
when `q ∈ (0, 1 / 2]` and satisfies `‖y k - yBar‖ = O(k ^ (-((1 - q) / (2 * q - 1))))` when
`q ∈ (1 / 2, 1)`. -/
theorem gialm_rates_of_hasAbsilKLPowerAt
    {h : E → EReal} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {A : E →L[ℝ] F} {b : F}
    (hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b)) {τ : ℝ≥0} {θ μ M q : ℝ}
    {x : ℕ → E} {y : ℕ → F} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {yBar : F}
    (hgialm : IsGIALMSequence h A b τ θ μ x y ε iSeq) (hε₀ : 0 ≤ ε 0)
    (hyBar : MapClusterPt yBar Filter.atTop y) (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hKL : HasAbsilKLPowerAt (TauCeti.moreauEnvelope (negDualLagrangeFn h A b) τ) yBar M q) :
    (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo y yBar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖y k - yBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) :=
  ((gialm_convergence_dichotomy hh_prop hh_conv hh_lsc hg_prop hgialm hε₀).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hyBar)).2.2.2.2.2 yBar M q hyBar hM hq hKL

end GIALMConvergence

/-! ### Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` -/

section Benchmark

/-- Concrete non-vacuity benchmark for `GIALM` on `E = EuclideanSpace ℝ (Fin 2)` and
`F = EuclideanSpace ℝ (Fin 1)`: with `h(x) = ‖x‖ ^ 2 / 2`, `A(x) = (x₀)`, `b = 0`, `τ = 1`,
`θ = 1 / 2`, and `μ = 3`, the explicit trajectory `y k = (1 / 2) ^ k • e₀`,
`x (k + 1) = (-(1 / 2) * (1 / 2) ^ k) • e₀`, `ε k = (1 / 4) * (1 / 2) ^ k`, and `iSeq k = 1`
inhabits `IsGIALMSequence`, `DualConstrainedMax h A 0 0`, `PrimalConstrainedMin h A 0 0`,
`Antitone ε`, `Tendsto ε atTop (𝓝 0)`, `Tendsto x atTop (𝓝 0)`, and R-linear convergence
`ConvergesRLinearlyTo y 0`. -/
theorem exists_euclidean_gialm_linear_witness :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → EReal)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 1))
      (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      TauCeti.IsProper h ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | h p.1 ≤ p.2} ∧
      LowerSemicontinuous h ∧
      TauCeti.IsProper (negDualLagrangeFn h A b) ∧
      IsGIALMSequence h A b 1 (1 / 2) 3 x y ε iSeq ∧
      0 < ε 0 ∧
      DualConstrainedMax h A b 0 ∧
      PrimalConstrainedMin h A b 0 ∧
      Antitone ε ∧
      Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto x Filter.atTop (𝓝 0) ∧
      ConvergesRLinearlyTo y 0 := by
  let h : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun z ↦ (z 0) • e₁
      map_add' := fun u v ↦ by simp [add_smul]
      map_smul' := fun c u ↦ by simp [mul_smul]
      cont := (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const) }
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₁
  let x : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | k + 1 => (-(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) • e₂
  let ε : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
  let iSeq : ℕ → ℕ := fun _ ↦ 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₁_0 : e₁ 0 = 1 := by simp [e₁]
  have he₂_0 : e₂ 0 = 1 := by simp [e₂]
  have he₂_1 : e₂ 1 = 0 := by simp [e₂]
  have hA_apply (z : EuclideanSpace ℝ (Fin 2)) : A z = (z 0) • e₁ := rfl
  have hnorm2 (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hinner_Ay (z : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
      ⟪w, A z - b⟫ = w 0 * z 0 := by
    rw [hA_apply, sub_zero, real_inner_smul_right]
    have hwe : ⟪w, e₁⟫ = w 0 := by simp [e₁, EuclideanSpace.inner_single_right]
    rw [hwe, mul_comm]
  have hdual_eq (w : EuclideanSpace ℝ (Fin 1)) :
      dualLagrangeFn h A b w = ((-‖w‖ ^ 2 / 2 : ℝ) : EReal) := by
    have hw_norm : ‖w‖ ^ 2 = (w 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
    rw [dualLagrangeFn_apply]
    refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
    · refine (iInf_le _ ((-(w 0)) • e₂)).trans ?_
      simp only [lagrangianEReal_apply, h, hinner_Ay, hnorm2, hw_norm, ← EReal.coe_add,
        EReal.coe_le_coe_iff, PiLp.smul_apply, smul_eq_mul, he₂_0, he₂_1]
      norm_num; linarith [sq_nonneg (w 0)]
    · simp only [lagrangianEReal_apply, h, hinner_Ay, hnorm2, hw_norm, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (z 0 + w 0), sq_nonneg (z 1)]
  have hneg_eq : negDualLagrangeFn h A b = fun w ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal) :=
    funext fun w ↦ by
      rw [negDualLagrangeFn_apply, hdual_eq, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
      ring
  have hg_prop : TauCeti.IsProper (negDualLagrangeFn h A b) :=
    hneg_eq ▸ TauCeti.isProper_half_norm_sq
  have hdual_max : DualConstrainedMax h A b 0 := by
    rw [dualConstrainedMax_iff]
    intro w
    simp only [hdual_eq, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero,
      EReal.coe_le_coe_iff]
    have hnn : 0 ≤ ‖w‖ ^ 2 / 2 := by positivity
    linarith
  have hprim_min : PrimalConstrainedMin h A b 0 := by
    refine ⟨by simp [hA_apply, b], by simp [h], fun z _ ↦ ?_⟩
    simp only [h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, EReal.coe_le_coe_iff]
    positivity
  have haug_val (z : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
      augLagrangianEReal h A b 1 z (y k) =
        (((z 0 ^ 2 + z 1 ^ 2) / 2 + (1 / 2 : ℝ) ^ k * z 0 +
          (1 / 2 : ℝ) * z 0 ^ 2 : ℝ) : EReal) := by
    rw [augLagrangianEReal_apply, lagrangianEReal_apply]
    have h1 : h z = (((z 0 ^ 2 + z 1 ^ 2) / 2 : ℝ) : EReal) := by simp [h, hnorm2]
    have h2 : ⟪y k, A z - b⟫ = (1 / 2 : ℝ) ^ k * z 0 := by
      rw [hinner_Ay]
      simp [y, he₁_0]
    have h3 : ((1 : ℝ≥0) : ℝ) / 2 * ‖A z - b‖ ^ 2 = (1 / 2 : ℝ) * z 0 ^ 2 := by
      rw [hA_apply, sub_zero, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
      norm_num
    simp only [NNReal.coe_one] at h3
    rw [h1, h2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith [h3]
  have hgialm : IsGIALMSequence h A b 1 (1 / 2) 3 x y ε iSeq := by
    refine ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, by norm_num, fun k ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · have hmin_k :
          augLagrangianEReal h A b 1 (x (k + 1)) (y k) ≤
            ⨅ z : EuclideanSpace ℝ (Fin 2), augLagrangianEReal h A b 1 z (y k) := by
        refine le_iInf fun z ↦ ?_
        rw [haug_val (x (k + 1)) k, haug_val z k, EReal.coe_le_coe_iff]
        simp only [x, PiLp.smul_apply, smul_eq_mul, he₂_0, he₂_1]
        nlinarith [sq_nonneg (z 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k), sq_nonneg (z 1)]
      exact hmin_k.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
    · have hres_norm : ‖b - A (x (k + 1))‖ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        simp only [b, zero_sub, norm_neg, hA_apply, x, PiLp.smul_apply, smul_eq_mul, he₂_0,
          norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
        norm_num
      rw [hres_norm]
      dsimp [iSeq, ε]
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    · dsimp [y, x, b]
      rw [hA_apply, sub_zero, one_smul, pow_succ', PiLp.smul_apply, smul_eq_mul, he₂_0]
      simp only [mul_one, ← add_smul]
      congr 1; ring
    · dsimp [iSeq, ε]; rw [pow_one, pow_succ']; ring
  have hy_lin : ConvergesRLinearlyTo y 0 := by
    refine convergesRLinearlyTo_of_eventually_le (μ := 1 / 2) (C := 1) (by norm_num) (by norm_num)
      (Eventually.of_forall fun k ↦ ?_)
    simp [y, dist_eq_norm, norm_smul, he₁_norm]
  have hx_lim : Tendsto x Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    cases k with
    | zero => simp [x]
    | succ k =>
      simp only [sub_zero, x, norm_smul, he₂_norm, mul_one, Real.norm_eq_abs, pow_succ']
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hε_lim : Tendsto ε Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [ε] using h0.const_mul (1 / 4 : ℝ)
  exact ⟨h, A, b, x, y, ε, iSeq, TauCeti.isProper_half_norm_sq,
    TauCeti.convex_epigraph_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq, hg_prop,
    hgialm, by norm_num [ε], hdual_max, hprim_min, hgialm.antitone_error (by norm_num [ε]),
    hε_lim, hx_lim, hy_lin⟩

end Benchmark

end Papers.arxiv_2303_08785

end
