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
public import Papers.arxiv_2303_08785.InexactGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Gradient-Based Inexact Proximal Point Method (GIPPM)

Formalization of Section 4 (introduction and Subsection 4.1) of Pham Duy Khanh,
Boris S. Mordukhovich, and Dat Ba Tran, *A New Inexact Gradient Descent Method with Applications to
Nonsmooth Convex Optimization* (`arXiv:2303.08785`), establishing the smoothness and Lipschitz
properties of Moreau envelopes and proximal mappings on Hilbert spaces, the Gradient-Based Inexact
Proximal Point Method (`GIPPM`), finite termination of its inner backtracking loop away from
minimizers, global convergence and Kurdyka–Łojasiewicz (`KL`) convergence rates via reduction to
inexact gradient descent on the Moreau envelope, automatic `KL` verification for semialgebraic
convex objectives, and extensions to relative-error and Rockafellar-type inexact proximal point
schemes.

## Main declarations

* `moreauEnvelope_convexOn`, `moreauEnvelope_contDiff_one`, `gradient_moreauEnvelope_eq`,
  `norm_gradient_moreauEnvelope_sub_le`, `lipschitzWith_gradient_moreauEnvelope`,
  `proximalMap_lipschitzWith_one`, `isStationaryPoint_moreauEnvelope_iff_isMinOn`,
  `isMinOn_of_isStationaryPoint_moreauEnvelope`: convexity, `C^{1,1}` smoothness, gradient
  representation, `1`-Lipschitz proximal mapping, and minimizer equivalence for the Moreau envelope.
* `IsGIPPMStepAccept`, `isGIPPMStepAccept_iff_isIGDStepAccept_moreauEnvelope`,
  `gippmBacktrackIndex`, `IsGIPPMSequence`, `gippmState`, `exists_isGIPPMSequence_of_approx`,
  `exists_isGIPPMSequence_of_step_invariant`: step-acceptance predicate, `IGD` equivalence, minimal
  backtracking index, `GIPPM` trajectories, and constructive oracle-driven runs.
* `exists_isGIPPMStepAccept_of_not_zero_mem_subdifferential`,
  `isGIPPMStepAccept_gippmBacktrackIndex`: finite termination of the `GIPPM` backtracking loop
  whenever `0 ∉ TauCeti.subdifferential (innerₗ E) g x_k`.
* `IsGIPPMSequence.toIsIGDSequence`, `gippm_convergence_dichotomy`,
  `gippm_tendsto_step_and_error_zero`, `gippm_isMinOn_of_mapClusterPt`,
  `gippm_tendsto_of_hasAbsilKLAt`, `gippm_rates_of_hasAbsilKLPowerAt`: global convergence dichotomy,
  monotone error decay `ε_k ↓ 0`, `‖x_k - p_k‖ → 0`, global optimality of accumulation points, and
  linear/polynomial `KL` rates for `GIPPM` (`2 < μ`).
* `isSemialgebraicEReal_moreauEnvelope`,
  `exists_hasAbsilKLPowerAt_moreauEnvelope_of_isSemialgebraicEReal`,
  `hasAbsilKLAt_moreauEnvelope_of_isSemialgebraicEReal`,
  `inexactProximal_convergence_of_eventually_relError`,
  `inexactProximal_convergence_of_relError`,
  `inexactProximal_convergence_of_gradRelError`,
  `inexactProximal_convergence_of_summable_relError`: automatic `KL` property of the Moreau
  envelope for semialgebraic convex functions on `EuclideanSpace ℝ (Fin n)` and relative-error /
  Rockafellar `(B)` inexact proximal point convergence.
* `exists_euclidean_gippm_witness`: non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`
  inhabiting `IsGIPPMSequence`, global optimality `IsMinOn g Set.univ 0`, and R-linear convergence.

## Source correspondence

From `main.tex` (`arXiv:2303.08785`), Section 4 intro and
Subsection 4.1 (lines 501–648):

* Lemma 4.1 (`\label{rela}`, lines 526–531):
  `moreauEnvelope_convexOn`, `moreauEnvelope_contDiff_one`, `gradient_moreauEnvelope_eq`,
  `norm_gradient_moreauEnvelope_sub_le`, `lipschitzWith_gradient_moreauEnvelope`,
  `proximalMap_lipschitzWith_one`, `isStationaryPoint_moreauEnvelope_iff_zero_mem_subdifferential`,
  `isStationaryPoint_moreauEnvelope_iff_isMinOn`, `isMinOn_of_isStationaryPoint_moreauEnvelope`.
* Algorithm 2 (`\label{ppm}`, lines 545–559):
  `IsGIPPMStepAccept`, `isGIPPMStepAccept_def`, `isGIPPMStepAccept_iff`,
  `isGIPPMStepAccept_iff_isIGDStepAccept_moreauEnvelope`, `gippmBacktrackIndex`,
  `gippmBacktrackIndex_def`, `IsGIPPMSequence`, `isGIPPMSequence_def`, `isGIPPMSequence_iff`,
  `gippmState`, `gippmState_zero`, `exists_isGIPPMSequence_of_approx`,
  `exists_isGIPPMSequence_of_step_invariant`.
* Remark 4.2 (lines 562–576):
  `exists_isGIPPMStepAccept_of_not_zero_mem_subdifferential`,
  `isGIPPMStepAccept_gippmBacktrackIndex`.
* Theorem 4.3 (`\label{theorem ppm}`, lines 580–619):
  `IsGIPPMSequence.toIsIGDSequence`, `gippm_convergence_dichotomy`,
  `gippm_tendsto_step_and_error_zero`, `gippm_isMinOn_of_mapClusterPt`,
  `gippm_tendsto_of_hasAbsilKLAt`, `gippm_rates_of_hasAbsilKLPowerAt`.
* Remark 4.4 (lines 623–648):
  `isSemialgebraicEReal_moreauEnvelope`,
  `exists_hasAbsilKLPowerAt_moreauEnvelope_of_isSemialgebraicEReal`,
  `hasAbsilKLAt_moreauEnvelope_of_isSemialgebraicEReal`,
  `inexactProximal_convergence_of_eventually_relError`,
  `inexactProximal_convergence_of_relError`,
  `inexactProximal_convergence_of_gradRelError`,
  `inexactProximal_convergence_of_summable_relError`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Asymptotics ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_08785

open Optimization

/-! ### Moreau envelope smoothness and proximal mapping regularity (Lemma 4.1) -/

section MoreauProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convexity of `TauCeti.moreauEnvelope g τ` on `Set.univ` for proper, lower semicontinuous `g`
with convex real epigraph and `0 < τ`. -/
theorem moreauEnvelope_convexOn {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (TauCeti.moreauEnvelope g τ) :=
  TauCeti.convexOn_moreauEnvelope hg hconv hlsc hτ

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `TauCeti.moreauEnvelope g τ` for
proper, lower semicontinuous `g` with convex real epigraph and `0 < τ`. -/
theorem moreauEnvelope_contDiff_one {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope g τ) := by
  refine contDiff_one_iff_hasFDerivAt.2
    ⟨fun x ↦ innerSL ℝ ((τ : ℝ)⁻¹ • (x - TauCeti.proximalMap g τ x)),
     (innerSL ℝ).continuous.comp
       (TauCeti.lipschitzWith_smul_sub_proximalMap hg hconv hlsc hτ).continuous,
     fun x ↦ ?_⟩
  convert (TauCeti.hasGradientAt_moreauEnvelope hg hconv hlsc hτ x).hasFDerivAt using 1
  ext w; simp

/-- Gradient formula `∇ (TauCeti.moreauEnvelope g τ) x = (τ : ℝ)⁻¹ • (x - proximalMap g τ x)`. -/
theorem gradient_moreauEnvelope_eq {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (x : E) :
    ∇ (TauCeti.moreauEnvelope g τ) x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap g τ x) :=
  TauCeti.gradient_moreauEnvelope hg hconv hlsc hτ x

/-- Global `(τ : ℝ)⁻¹`-Lipschitz continuity of `∇ (TauCeti.moreauEnvelope g τ)`. -/
theorem lipschitzWith_gradient_moreauEnvelope {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) :
    LipschitzWith τ⁻¹ (∇ (TauCeti.moreauEnvelope g τ)) :=
  TauCeti.lipschitzWith_gradient_moreauEnvelope hg hconv hlsc hτ

/-- Norm Lipschitz bound
`‖∇ (moreauEnvelope g τ) x - ∇ (moreauEnvelope g τ) y‖ ≤ (τ : ℝ)⁻¹ * ‖x - y‖`. -/
theorem norm_gradient_moreauEnvelope_sub_le {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (x y : E) :
    ‖∇ (TauCeti.moreauEnvelope g τ) x - ∇ (TauCeti.moreauEnvelope g τ) y‖ ≤
      (τ : ℝ)⁻¹ * ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_gradient_moreauEnvelope hg hconv hlsc hτ).dist_le_mul x y

/-- Nonexpansiveness (`LipschitzWith 1`) of `TauCeti.proximalMap g τ`. -/
theorem proximalMap_lipschitzWith_one {g : E → EReal} {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) :
    LipschitzWith 1 (TauCeti.proximalMap g τ) :=
  TauCeti.lipschitzWith_proximalMap hg hconv hlsc hτ

/-- A point `xBar` is a stationary point of `TauCeti.moreauEnvelope g τ` (`0 < τ`) if and only if
`0 ∈ TauCeti.subdifferential (innerₗ E) g xBar`. -/
theorem isStationaryPoint_moreauEnvelope_iff_zero_mem_subdifferential {g : E → EReal} {τ : ℝ≥0}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (xBar : E) :
    IsStationaryPoint (TauCeti.moreauEnvelope g τ) xBar ↔
      (0 : E) ∈ TauCeti.subdifferential (innerₗ E) g xBar := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  rw [isStationaryPoint_iff, gradient_moreauEnvelope_eq hg hconv hlsc hτ xBar,
    ← TauCeti.proximalMap_eq_self_iff_zero_mem_subdifferential hg hconv hlsc hτ xBar]
  exact ⟨fun h0 ↦ (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hτ_ne))).symm,
    fun hfix ↦ by simp [hfix]⟩

/-- A point `xBar` is a stationary point of `TauCeti.moreauEnvelope g τ` (`0 < τ`) if and only if
`xBar` is a global minimizer of `g` on `Set.univ`. -/
theorem isStationaryPoint_moreauEnvelope_iff_isMinOn {g : E → EReal} {τ : ℝ≥0}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (xBar : E) :
    IsStationaryPoint (TauCeti.moreauEnvelope g τ) xBar ↔ IsMinOn g Set.univ xBar := by
  rw [isStationaryPoint_moreauEnvelope_iff_zero_mem_subdifferential hg hconv hlsc hτ xBar,
    TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ E) hg xBar]

/-- Every stationary point of `TauCeti.moreauEnvelope g τ` (`0 < τ`) is a global minimizer of
`g`. -/
theorem isMinOn_of_isStationaryPoint_moreauEnvelope {g : E → EReal} {τ : ℝ≥0}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) {xBar : E}
    (hstat : IsStationaryPoint (TauCeti.moreauEnvelope g τ) xBar) :
    IsMinOn g Set.univ xBar :=
  (isStationaryPoint_moreauEnvelope_iff_isMinOn hg hconv hlsc hτ xBar).1 hstat

end MoreauProperties

/-! ### GIPPM step acceptance, backtracking termination, and trajectories (Algorithm 2) -/

section GIPPMAlgorithm

variable {E : Type*} [NormedAddCommGroup E]

/-- Step-acceptance condition of the Gradient-Based Inexact Proximal Point Method (`GIPPM`) at
iterate `x_k` with proximal parameter `τ`, error tolerance `ε_k`, reduction factor `θ`, and
scaling factor `μ`: `‖p_k - proximalMap g τ x_k‖ ≤ τ * (θ ^ i_k * ε_k)` and
`τ * μ * (θ ^ i_k * ε_k) < ‖x_k - p_k‖`. -/
@[expose] def IsGIPPMStepAccept (g : E → EReal) (τ : ℝ≥0) (θ μ ε_k : ℝ) (x_k p_k : E)
    (i_k : ℕ) : Prop :=
  ‖p_k - TauCeti.proximalMap g τ x_k‖ ≤ (τ : ℝ) * (θ ^ i_k * ε_k) ∧
    (τ : ℝ) * μ * (θ ^ i_k * ε_k) < ‖x_k - p_k‖

/-- Definitional unfolding of `IsGIPPMStepAccept`. -/
theorem isGIPPMStepAccept_def (g : E → EReal) (τ : ℝ≥0) (θ μ ε_k : ℝ) (x_k p_k : E) (i_k : ℕ) :
    IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k =
      (‖p_k - TauCeti.proximalMap g τ x_k‖ ≤ (τ : ℝ) * (θ ^ i_k * ε_k) ∧
        (τ : ℝ) * μ * (θ ^ i_k * ε_k) < ‖x_k - p_k‖) := rfl

@[simp, grind =]
theorem isGIPPMStepAccept_iff {g : E → EReal} {τ : ℝ≥0} {θ μ ε_k : ℝ} {x_k p_k : E} {i_k : ℕ} :
    IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k ↔
      ‖p_k - TauCeti.proximalMap g τ x_k‖ ≤ (τ : ℝ) * (θ ^ i_k * ε_k) ∧
        (τ : ℝ) * μ * (θ ^ i_k * ε_k) < ‖x_k - p_k‖ := Iff.rfl

/-- Any accepted `GIPPM` step with `0 < τ` and `0 < θ` forces `0 ≤ ε_k`. -/
theorem nonneg_of_isGIPPMStepAccept {g : E → EReal} {τ : ℝ≥0} {θ μ ε_k : ℝ} {x_k p_k : E}
    {i_k : ℕ} (hτ : 0 < τ) (hθ : 0 < θ) (hacc : IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k) :
    0 ≤ ε_k :=
  nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hacc.1) (NNReal.coe_pos.2 hτ))
    (pow_pos hθ i_k)

/-- Any accepted `GIPPM` step with `0 ≤ μ` produces a strictly nonzero step `0 < ‖x_k - p_k‖`. -/
theorem norm_sub_pos_of_isGIPPMStepAccept {g : E → EReal} {τ : ℝ≥0} {θ μ ε_k : ℝ} {x_k p_k : E}
    {i_k : ℕ} (hμ : 0 ≤ μ) (hacc : IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k) :
    0 < ‖x_k - p_k‖ := by
  have h1 : 0 ≤ (τ : ℝ) * (θ ^ i_k * ε_k) := (norm_nonneg _).trans hacc.1
  have h2 : 0 ≤ (τ : ℝ) * μ * (θ ^ i_k * ε_k) := by
    calc 0 ≤ μ * ((τ : ℝ) * (θ ^ i_k * ε_k)) := mul_nonneg hμ h1
      _ = (τ : ℝ) * μ * (θ ^ i_k * ε_k) := by ring
  exact lt_of_le_of_lt h2 hacc.2

/-- Constructive minimal backtracking exponent `i_k : ℕ` for `GIPPM` along a trial sequence
`pTrial : ℕ → E`, returning the smallest `i` satisfying
`IsGIPPMStepAccept g τ θ μ ε_k x_k (pTrial i) i` when one exists and `0` otherwise. -/
@[expose] def gippmBacktrackIndex (g : E → EReal) (τ : ℝ≥0) (θ μ ε_k : ℝ) (x_k : E)
    (pTrial : ℕ → E) : ℕ :=
  by classical exact
    if h : ∃ i : ℕ, IsGIPPMStepAccept g τ θ μ ε_k x_k (pTrial i) i then Nat.find h else 0

/-- Definitional unfolding of `gippmBacktrackIndex`. -/
theorem gippmBacktrackIndex_def (g : E → EReal) (τ : ℝ≥0) (θ μ ε_k : ℝ) (x_k : E)
    (pTrial : ℕ → E) :
    gippmBacktrackIndex g τ θ μ ε_k x_k pTrial =
      (by classical exact
        if h : ∃ i : ℕ, IsGIPPMStepAccept g τ θ μ ε_k x_k (pTrial i) i then Nat.find h else 0) :=
  rfl

/-- Minimality of `gippmBacktrackIndex`: every strictly smaller exponent `j` fails
`IsGIPPMStepAccept`. -/
theorem not_isGIPPMStepAccept_of_lt_gippmBacktrackIndex {g : E → EReal} {τ : ℝ≥0} {θ μ ε_k : ℝ}
    {x_k : E} {pTrial : ℕ → E} {j : ℕ}
    (hj : j < gippmBacktrackIndex g τ θ μ ε_k x_k pTrial) :
    ¬ IsGIPPMStepAccept g τ θ μ ε_k x_k (pTrial j) j := by
  classical
  rw [gippmBacktrackIndex_def] at hj
  split_ifs at hj with hex
  · exact Nat.find_min hex hj
  · exact (Nat.not_lt_zero j hj).elim

/-- An iterative trajectory `(x, p, ε, iSeq)` is generated by the Gradient-Based Inexact Proximal
Point Method (`GIPPM`) for `g : E → EReal` with proximal parameter `τ`, error reduction factor
`θ`, and error scaling factor `μ` if `0 < τ`, `θ ∈ (0, 1)`, `1 < μ`, and at every iteration
`k : ℕ`: `IsGIPPMStepAccept g τ θ μ (ε k) (x k) (p k) (iSeq k)`, `x (k + 1) = p k`, and
`ε (k + 1) = θ ^ iSeq k * ε k`. -/
@[expose] def IsGIPPMSequence (g : E → EReal) (τ : ℝ≥0) (θ μ : ℝ) (x p : ℕ → E) (ε : ℕ → ℝ)
    (iSeq : ℕ → ℕ) : Prop :=
  0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
    ∀ k : ℕ, IsGIPPMStepAccept g τ θ μ (ε k) (x k) (p k) (iSeq k) ∧
      x (k + 1) = p k ∧ ε (k + 1) = θ ^ iSeq k * ε k

/-- Definitional unfolding of `IsGIPPMSequence`. -/
theorem isGIPPMSequence_def (g : E → EReal) (τ : ℝ≥0) (θ μ : ℝ) (x p : ℕ → E) (ε : ℕ → ℝ)
    (iSeq : ℕ → ℕ) :
    IsGIPPMSequence g τ θ μ x p ε iSeq =
      (0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
        ∀ k : ℕ, IsGIPPMStepAccept g τ θ μ (ε k) (x k) (p k) (iSeq k) ∧
          x (k + 1) = p k ∧ ε (k + 1) = θ ^ iSeq k * ε k) := rfl

@[simp, grind =]
theorem isGIPPMSequence_iff {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E} {ε : ℕ → ℝ}
    {iSeq : ℕ → ℕ} :
    IsGIPPMSequence g τ θ μ x p ε iSeq ↔
      0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 1 < μ ∧
        ∀ k : ℕ, IsGIPPMStepAccept g τ θ μ (ε k) (x k) (p k) (iSeq k) ∧
          x (k + 1) = p k ∧ ε (k + 1) = θ ^ iSeq k * ε k := Iff.rfl

/-- Every error value `ε k` along an `IsGIPPMSequence` is nonnegative. -/
theorem IsGIPPMSequence.error_nonneg {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (k : ℕ) :
    0 ≤ ε k :=
  nonneg_of_isGIPPMStepAccept hgp.1 hgp.2.1.1 (hgp.2.2.2 k).1

/-- If `0 < ε 0`, then `0 < ε k` holds for every `k` along an `IsGIPPMSequence`. -/
theorem IsGIPPMSequence.error_pos_of_pos {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hε₀ : 0 < ε 0)
    (k : ℕ) : 0 < ε k := by
  induction k with
  | zero => exact hε₀
  | succ k ih => rw [(hgp.2.2.2 k).2.2]; exact mul_pos (pow_pos hgp.2.1.1 (iSeq k)) ih

/-- The error sequence `ε` along an `IsGIPPMSequence` is nonincreasing (`Antitone ε`). -/
theorem IsGIPPMSequence.antitone_error {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) : Antitone ε :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [(hgp.2.2.2 k).2.2]
    exact mul_le_of_le_one_left (hgp.error_nonneg k) (pow_le_one₀ hgp.2.1.1.le hgp.2.1.2.le)

/-- Along an `IsGIPPMSequence`, `‖p k - proximalMap g τ (x k)‖ ≤ τ * ε (k + 1)` for all `k`. -/
theorem IsGIPPMSequence.norm_sub_proximalMap_le_error_succ {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ}
    {x p : ℕ → E} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq)
    (k : ℕ) :
    ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤ (τ : ℝ) * ε (k + 1) := by
  rw [(hgp.2.2.2 k).2.2]; exact (hgp.2.2.2 k).1.1

/-- Along an `IsGIPPMSequence`, `τ * μ * ε (k + 1) < ‖x k - p k‖` for all `k`. -/
theorem IsGIPPMSequence.mul_error_succ_lt_norm_sub {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ}
    {x p : ℕ → E} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq)
    (k : ℕ) :
    (τ : ℝ) * μ * ε (k + 1) < ‖x k - p k‖ := by
  rw [(hgp.2.2.2 k).2.2]; exact (hgp.2.2.2 k).1.2

/-- Constructive state `(x_k, ε_k)` of the `GIPPM` method driven by an inexact proximal oracle
`approx : E → ℝ → E` starting from `(x₀, ε₀)`. -/
@[expose] def gippmState (g : E → EReal) (approx : E → ℝ → E) (τ : ℝ≥0) (θ μ : ℝ) (x₀ : E)
    (ε₀ : ℝ) : ℕ → E × ℝ
  | 0 => (x₀, ε₀)
  | k + 1 =>
    let st := gippmState g approx τ θ μ x₀ ε₀ k
    let i_k := gippmBacktrackIndex g τ θ μ st.2 st.1
      (fun j ↦ approx st.1 ((τ : ℝ) * (θ ^ j * st.2)))
    (approx st.1 ((τ : ℝ) * (θ ^ i_k * st.2)), θ ^ i_k * st.2)

@[simp, grind =]
theorem gippmState_zero (g : E → EReal) (approx : E → ℝ → E) (τ : ℝ≥0) (θ μ : ℝ) (x₀ : E)
    (ε₀ : ℝ) : gippmState g approx τ θ μ x₀ ε₀ 0 = (x₀, ε₀) := rfl

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bridge between `IsGIPPMStepAccept` and `IsIGDStepAccept` on `TauCeti.moreauEnvelope g τ`: for
`0 < τ`, `p_k` satisfies the `GIPPM` acceptance criteria at `(x_k, ε_k, i_k)` if and only if
`g_k = (τ : ℝ)⁻¹ • (x_k - p_k)` satisfies the `IGD` acceptance criteria for
`TauCeti.moreauEnvelope g τ`. -/
theorem isGIPPMStepAccept_iff_isIGDStepAccept_moreauEnvelope {g : E → EReal} {τ : ℝ≥0}
    {θ μ ε_k : ℝ} {x_k p_k : E} {i_k : ℕ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) :
    IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k ↔
      IsIGDStepAccept (TauCeti.moreauEnvelope g τ) θ μ ε_k x_k
        ((τ : ℝ)⁻¹ • (x_k - p_k)) i_k := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  rw [isGIPPMStepAccept_iff, isIGDStepAccept_iff, gradient_moreauEnvelope_eq hg hconv hlsc hτ x_k]
  have herr_norm :
      ‖(τ : ℝ)⁻¹ • (x_k - p_k) - (τ : ℝ)⁻¹ • (x_k - TauCeti.proximalMap g τ x_k)‖ =
        (τ : ℝ)⁻¹ * ‖p_k - TauCeti.proximalMap g τ x_k‖ := by
    rw [← smul_sub,
      show (x_k - p_k) - (x_k - TauCeti.proximalMap g τ x_k) =
        TauCeti.proximalMap g τ x_k - p_k by abel,
      norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev]
  have hg_norm : ‖(τ : ℝ)⁻¹ • (x_k - p_k)‖ = (τ : ℝ)⁻¹ * ‖x_k - p_k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le]
  rw [herr_norm, hg_norm, inv_mul_le_iff₀ hτ_pos, lt_inv_mul_iff₀ hτ_pos, mul_assoc]

/-- **Finite termination of the `GIPPM` backtracking loop away from minimizers (Remark 4.2)**:
if `θ ∈ (0, 1)`, `0 < τ`, `0 ∉ TauCeti.subdifferential (innerₗ E) g x_k`, and
`‖pTrial i - proximalMap g τ x_k‖ ≤ τ * (θ ^ i * ε_k)` for all `i : ℕ`, then `IsGIPPMStepAccept`
holds at some index `i`. -/
theorem exists_isGIPPMStepAccept_of_not_zero_mem_subdifferential {g : E → EReal} {τ : ℝ≥0}
    {θ μ ε_k : ℝ} {x_k : E} {pTrial : ℕ → E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo 0 1)
    (hsub : (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g x_k)
    (htrial : ∀ i : ℕ, ‖pTrial i - TauCeti.proximalMap g τ x_k‖ ≤ (τ : ℝ) * (θ ^ i * ε_k)) :
    ∃ i : ℕ, IsGIPPMStepAccept g τ θ μ ε_k x_k (pTrial i) i := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hstat : ¬ IsStationaryPoint (TauCeti.moreauEnvelope g τ) x_k := fun hs ↦
    hsub ((isStationaryPoint_moreauEnvelope_iff_zero_mem_subdifferential hg hconv hlsc hτ x_k).1 hs)
  have hgtrial : ∀ i : ℕ,
      ‖(τ : ℝ)⁻¹ • (x_k - pTrial i) - ∇ (TauCeti.moreauEnvelope g τ) x_k‖ ≤ θ ^ i * ε_k :=
    fun i ↦ by
      rw [gradient_moreauEnvelope_eq hg hconv hlsc hτ x_k, ← smul_sub,
        show (x_k - pTrial i) - (x_k - TauCeti.proximalMap g τ x_k) =
          TauCeti.proximalMap g τ x_k - pTrial i by abel,
        norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev,
        inv_mul_le_iff₀ hτ_pos]
      exact htrial i
  obtain ⟨i, hi⟩ := exists_isIGDStepAccept_of_forall_norm_sub_le (μ := μ) hθ hstat hgtrial
  exact ⟨i, (isGIPPMStepAccept_iff_isIGDStepAccept_moreauEnvelope hg hconv hlsc hτ).2 hi⟩

/-- When `0 ∉ TauCeti.subdifferential (innerₗ E) g x_k` (`0 < τ`, `θ ∈ (0, 1)`),
`gippmBacktrackIndex` selects an accepted proximal step whenever
`∀ i, ‖pTrial i - proximalMap g τ x_k‖ ≤ τ * (θ ^ i * ε_k)`. -/
theorem isGIPPMStepAccept_gippmBacktrackIndex {g : E → EReal} {τ : ℝ≥0} {θ μ ε_k : ℝ} {x_k : E}
    {pTrial : ℕ → E} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo 0 1)
    (hsub : (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g x_k)
    (htrial : ∀ i : ℕ, ‖pTrial i - TauCeti.proximalMap g τ x_k‖ ≤ (τ : ℝ) * (θ ^ i * ε_k)) :
    IsGIPPMStepAccept g τ θ μ ε_k x_k
      (pTrial (gippmBacktrackIndex g τ θ μ ε_k x_k pTrial))
      (gippmBacktrackIndex g τ θ μ ε_k x_k pTrial) := by
  classical
  have hex := exists_isGIPPMStepAccept_of_not_zero_mem_subdifferential (μ := μ)
    hg hconv hlsc hτ hθ hsub htrial
  rw [gippmBacktrackIndex_def]
  split_ifs
  exact Nat.find_spec hex

/-- Any oracle `approx` satisfying `‖approx y δ - proximalMap g τ y‖ ≤ δ` for all `δ > 0` generates
a valid `IsGIPPMSequence` from `(x₀, ε₀)` (`0 < ε₀`) whenever
`0 ∉ TauCeti.subdifferential (innerₗ E) g (gippmState g approx τ θ μ x₀ ε₀ k).1` for all `k`. -/
theorem exists_isGIPPMSequence_of_approx {g : E → EReal} {approx : E → ℝ → E} {τ : ℝ≥0}
    {θ μ : ℝ} {x₀ : E} {ε₀ : ℝ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 1 < μ)
    (hε₀ : 0 < ε₀)
    (happrox : ∀ y : E, ∀ δ > 0, ‖approx y δ - TauCeti.proximalMap g τ y‖ ≤ δ)
    (hsub : ∀ k : ℕ,
      (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g
        (gippmState g approx τ θ μ x₀ ε₀ k).1) :
    ∃ (x p : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      x 0 = x₀ ∧ ε 0 = ε₀ ∧ (∀ k, p k = approx (x k) ((τ : ℝ) * (θ ^ iSeq k * ε k))) ∧
      IsGIPPMSequence g τ θ μ x p ε iSeq := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  let x : ℕ → E := fun k ↦ (gippmState g approx τ θ μ x₀ ε₀ k).1
  let ε : ℕ → ℝ := fun k ↦ (gippmState g approx τ θ μ x₀ ε₀ k).2
  let iSeq : ℕ → ℕ := fun k ↦
    gippmBacktrackIndex g τ θ μ (ε k) (x k)
      (fun j ↦ approx (x k) ((τ : ℝ) * (θ ^ j * ε k)))
  let p : ℕ → E := fun k ↦ approx (x k) ((τ : ℝ) * (θ ^ iSeq k * ε k))
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by
    induction k with
    | zero => exact hε₀
    | succ k ih => exact mul_pos (pow_pos hθ.1 (iSeq k)) ih
  refine ⟨x, p, ε, iSeq, rfl, rfl, fun _ ↦ rfl, hτ, hθ, hμ, fun k ↦ ⟨?_, rfl, rfl⟩⟩
  exact isGIPPMStepAccept_gippmBacktrackIndex hg hconv hlsc hτ hθ (hsub k) fun j ↦
    happrox (x k) ((τ : ℝ) * (θ ^ j * ε k))
      (mul_pos hτ_pos (mul_pos (pow_pos hθ.1 j) (hε_pos k)))

/-- If `0 ∉ TauCeti.subdifferential (innerₗ E) g x₀` and every accepted `GIPPM` step preserves
non-minimality, then `gippmState` never hits a minimizer and yields a constructive
`IsGIPPMSequence`. -/
theorem exists_isGIPPMSequence_of_step_invariant {g : E → EReal} {approx : E → ℝ → E} {τ : ℝ≥0}
    {θ μ : ℝ} {x₀ : E} {ε₀ : ℝ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 1 < μ)
    (hε₀ : 0 < ε₀)
    (happrox : ∀ y : E, ∀ δ > 0, ‖approx y δ - TauCeti.proximalMap g τ y‖ ≤ δ)
    (hsub₀ : (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g x₀)
    (hinv : ∀ {x_k p_k : E} {ε_k : ℝ} {i_k : ℕ},
      IsGIPPMStepAccept g τ θ μ ε_k x_k p_k i_k →
        (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g p_k) :
    ∃ (x p : ℕ → E) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      x 0 = x₀ ∧ ε 0 = ε₀ ∧ (∀ k, p k = approx (x k) ((τ : ℝ) * (θ ^ iSeq k * ε k))) ∧
      IsGIPPMSequence g τ θ μ x p ε iSeq := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hboth : ∀ k : ℕ,
      0 < (gippmState g approx τ θ μ x₀ ε₀ k).2 ∧
        (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g
          (gippmState g approx τ θ μ x₀ ε₀ k).1 := fun k ↦ by
    induction k with
    | zero => exact ⟨hε₀, hsub₀⟩
    | succ k ih =>
      let st := gippmState g approx τ θ μ x₀ ε₀ k
      let i_k := gippmBacktrackIndex g τ θ μ st.2 st.1
        (fun j ↦ approx st.1 ((τ : ℝ) * (θ ^ j * st.2)))
      have hacc : IsGIPPMStepAccept g τ θ μ st.2 st.1
          (approx st.1 ((τ : ℝ) * (θ ^ i_k * st.2))) i_k :=
        isGIPPMStepAccept_gippmBacktrackIndex hg hconv hlsc hτ hθ ih.2 fun j ↦
          happrox st.1 ((τ : ℝ) * (θ ^ j * st.2))
            (mul_pos hτ_pos (mul_pos (pow_pos hθ.1 j) ih.1))
      exact ⟨mul_pos (pow_pos hθ.1 i_k) ih.1, hinv hacc⟩
  exact exists_isGIPPMSequence_of_approx hg hconv hlsc hτ hθ hμ hε₀ happrox fun k ↦ (hboth k).2

end GIPPMAlgorithm

/-! ### Global convergence and KL convergence rates for GIPPM (Theorem 4.3) -/

section GIPPMConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Reduction of `GIPPM` to `IGD` on the Moreau envelope**: any `IsGIPPMSequence` for proper,
lower semicontinuous `g` with convex real epigraph generates an `IsIGDSequence` for
`TauCeti.moreauEnvelope g τ` with smoothness constant `L = (τ : ℝ)⁻¹` and approximate gradients
`g_k = (τ : ℝ)⁻¹ • (x_k - p_k)`. -/
theorem IsGIPPMSequence.toIsIGDSequence {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) :
    IsIGDSequence (TauCeti.moreauEnvelope g τ) (τ : ℝ)⁻¹ θ μ x
      (fun k ↦ (τ : ℝ)⁻¹ • (x k - p k)) ε iSeq := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hgp.1
  refine ⟨inv_pos.2 hτ_pos, hgp.2.1, hgp.2.2.1, fun k ↦ ⟨?_, ?_, (hgp.2.2.2 k).2.2⟩⟩
  · exact (isGIPPMStepAccept_iff_isIGDStepAccept_moreauEnvelope hg hconv hlsc hgp.1).1
      (hgp.2.2.2 k).1
  · rw [(hgp.2.2.2 k).2.1, inv_inv, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul,
      sub_sub_cancel]

/-- Every iterate `x k` along an `IsGIPPMSequence` (`0 < τ`) avoids `0 ∈ ∂g(x k)` and is not a
global minimizer of `g`. -/
theorem IsGIPPMSequence.not_zero_mem_subdifferential {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ}
    {x p : ℕ → E} {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (k : ℕ) :
    (0 : E) ∉ TauCeti.subdifferential (innerₗ E) g (x k) := by
  intro h0
  have hstat :=
    (isStationaryPoint_moreauEnvelope_iff_zero_mem_subdifferential hg hconv hlsc hgp.1 (x k)).2 h0
  exact (hgp.toIsIGDSequence hg hconv hlsc).not_isStationaryPoint k hstat

/-- **Global convergence dichotomy, monotone error decay `ε_k ↓ 0`, and `KL` convergence rates for
`GIPPM` (`μ > 2`, Theorem 4.3)**: along any `IsGIPPMSequence g τ θ μ x p ε iSeq` with `2 < μ` for
proper, lower semicontinuous `g` with convex real epigraph, either `‖x k‖ → ∞`, or:
1. `ε_k ↓ 0` and `‖x k - p k‖ → 0`;
2. every accumulation point `xBar` of `x` is a global minimizer of `g`;
3. at any accumulation point `xBar` where `TauCeti.moreauEnvelope g τ` satisfies `HasAbsilKLAt`,
   `x k → xBar`;
4. at any accumulation point `xBar` where `TauCeti.moreauEnvelope g τ` satisfies
   `HasAbsilKLPowerAt` (`0 < M`, `q ∈ (0, 1)`), `x` converges R-linearly to `xBar` for
   `q ∈ (0, 1 / 2]` and `‖x k - xBar‖ = O(k ^ (-((1 - q) / (2 * q - 1))))` for `q ∈ (1 / 2, 1)`. -/
theorem gippm_convergence_dichotomy {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hμ : 2 < μ) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      ((Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0)) ∧
       Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → IsMinOn g Set.univ xBar) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x →
         HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hgp.1
  have hf_diff : Differentiable ℝ (TauCeti.moreauEnvelope g τ) :=
    TauCeti.differentiable_moreauEnvelope hg hconv hlsc hgp.1
  have hlip : ∀ u v : E,
      ‖∇ (TauCeti.moreauEnvelope g τ) u - ∇ (TauCeti.moreauEnvelope g τ) v‖ ≤
        (τ : ℝ)⁻¹ * ‖u - v‖ :=
    norm_gradient_moreauEnvelope_sub_le hg hconv hlsc hgp.1
  have higd := hgp.toIsIGDSequence hg hconv hlsc
  rcases igd_convergence_dichotomy hf_diff hlip higd hμ with
    hdiv | ⟨⟨hanti, hε_zero⟩, ⟨hgrad_zero, hg_zero⟩, hkl_conv, hkl_rates⟩
  · exact Or.inl hdiv
  · right
    have hstep_zero : Tendsto (fun k ↦ ‖x k - p k‖) atTop (𝓝 0) := by
      have hg_norm : Tendsto (fun k ↦ ‖(τ : ℝ)⁻¹ • (x k - p k)‖) atTop (𝓝 0) := by
        simpa using hg_zero.norm
      have hmul : Tendsto (fun k ↦ (τ : ℝ) * ‖(τ : ℝ)⁻¹ • (x k - p k)‖) atTop (𝓝 0) := by
        simpa using hg_norm.const_mul (τ : ℝ)
      refine hmul.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, ← mul_assoc,
        mul_inv_cancel₀ hτ_pos.ne', one_mul]
    refine ⟨⟨hanti, hε_zero⟩, hstep_zero, ?_, hkl_conv, fun xBar M q hacc hM hq hKL ↦
      ⟨fun hq₁ ↦ (hkl_rates xBar M q hacc hM hq hKL).1 hq₁ |>.1,
       fun hq₂ ↦ (hkl_rates xBar M q hacc hM hq hKL).2 hq₂ |>.1⟩⟩
    intro xBar hacc
    exact isMinOn_of_isStationaryPoint_moreauEnvelope hg hconv hlsc hgp.1
      (isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hlip hacc hgrad_zero)

/-- Along an `IsGIPPMSequence` with `2 < μ` that does not diverge in norm (`¬ (‖x k‖ → ∞)`),
`ε_k ↓ 0` and `‖x k - p k‖ → 0`. -/
theorem gippm_tendsto_step_and_error_zero {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hμ : 2 < μ)
    (hbdd : ¬ Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop) :
    Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) := by
  obtain ⟨⟨hanti, hε⟩, hstep, _, _, _⟩ :=
    (gippm_convergence_dichotomy hg hconv hlsc hgp hμ).resolve_left hbdd
  exact ⟨hanti, hε, hstep⟩

/-- Every accumulation point `xBar` of an `IsGIPPMSequence` with `2 < μ` is a global minimizer of
`g` on `Set.univ`. -/
theorem gippm_isMinOn_of_mapClusterPt {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {xBar : E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x) :
    IsMinOn g Set.univ xBar :=
  ((gippm_convergence_dichotomy hg hconv hlsc hgp hμ).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2.1 xBar hacc

/-- Global iterate convergence `x k → xBar` for `GIPPM` (`2 < μ`) at any accumulation point `xBar`
where `TauCeti.moreauEnvelope g τ` satisfies `HasAbsilKLAt`. -/
theorem gippm_tendsto_of_hasAbsilKLAt {g : E → EReal} {τ : ℝ≥0} {θ μ : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {xBar : E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hKL : HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar) :
    Tendsto x Filter.atTop (𝓝 xBar) :=
  ((gippm_convergence_dichotomy hg hconv hlsc hgp hμ).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2.2.1 xBar hacc hKL

/-- Linear and polynomial convergence rates of iterates for `GIPPM` (`2 < μ`) at any accumulation
point `xBar` where `TauCeti.moreauEnvelope g τ` satisfies `HasAbsilKLPowerAt` (`0 < M`,
`q ∈ (0, 1)`). -/
theorem gippm_rates_of_hasAbsilKLPowerAt {g : E → EReal} {τ : ℝ≥0} {θ μ M q : ℝ} {x p : ℕ → E}
    {ε : ℕ → ℝ} {iSeq : ℕ → ℕ} {xBar : E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hgp : IsGIPPMSequence g τ θ μ x p ε iSeq) (hμ : 2 < μ)
    (hacc : MapClusterPt xBar Filter.atTop x) (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hKL : HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q) :
    (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))) :=
  ((gippm_convergence_dichotomy hg hconv hlsc hgp hμ).resolve_left
    (not_tendsto_norm_atTop_of_mapClusterPt hacc)).2.2.2.2 xBar M q hacc hM hq hKL

end GIPPMConvergence

/-! ### Semialgebraic KL and relative-error / Rockafellar IPPM extensions (Remark 4.4) -/

section RemarkExtensions

/-- **Preservation of semialgebraicity under the Moreau envelope (Remark 4.4(i))**: if
`g : EuclideanSpace ℝ (Fin n) → EReal` is proper, lower semicontinuous, has convex real epigraph,
and its coordinate pullback `y ↦ g (WithLp.toLp 2 y)` is `VariationalAnalysis.IsSemialgebraicEReal`,
then for every `0 < τ`, `y ↦ (TauCeti.moreauEnvelope g τ (WithLp.toLp 2 y) : EReal)` is
`VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_moreauEnvelope {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {τ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ g (WithLp.toLp 2 y))) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ (TauCeti.moreauEnvelope g τ (WithLp.toLp 2 y) : EReal)) := by
  let P_pen : MvPolynomial (Fin (n + n)) ℝ :=
    ∑ i : Fin n,
      (MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.X (Fin.natAdd n i)) ^ 2 *
        MvPolynomial.C ((2 * (τ : ℝ))⁻¹)
  let G : (Fin (n + n) → ℝ) → EReal :=
    fun w ↦ g (WithLp.toLp 2 (w ∘ Fin.natAdd n)) + (MvPolynomial.eval w P_pen : EReal)
  have hG_sa : VariationalAnalysis.IsSemialgebraicEReal G :=
    VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_preimage_coord hsa (Fin.natAdd n))
      (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P_pen)
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hinf_eq : ∀ y : Fin n → ℝ,
      (⨅ u : Fin n → ℝ, G (Fin.append y u)) =
        ((TauCeti.moreauEnvelope g τ (WithLp.toLp 2 y) : ℝ) : EReal) := fun y ↦ by
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hg hconv hlsc hτ, TauCeti.moreauYosida_eq_iInf]
    symm
    refine Equiv.iInf_congr e.symm.toEquiv fun z ↦ ?_
    have hright : WithLp.toLp 2 (Fin.append y (e.symm z) ∘ Fin.natAdd n) = z := by
      have hcomp : Fin.append y (e.symm z) ∘ Fin.natAdd n = e.symm z :=
        funext fun i ↦ Fin.append_right y (e.symm z) i
      rw [hcomp]; exact e.apply_symm_apply z
    have hpen : MvPolynomial.eval (Fin.append y (e.symm z)) P_pen =
        ‖WithLp.toLp 2 y - z‖ ^ 2 / (2 * (τ : ℝ)) := by
      simp only [P_pen, map_sum, map_mul, map_pow, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Fin.append_left, Fin.append_right]
      rw [PiLp.norm_sq_eq_of_L2, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    dsimp [G]
    rw [hright, hpen, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  convert isSemialgebraicEReal_iInf_append hG_sa fun y ↦ by
    rw [hinf_eq y]; exact EReal.coe_ne_bot _ using 1
  ext y
  exact (hinf_eq y).symm

/-- **Automatic power-law Absil KL of the Moreau envelope of a semialgebraic convex function
(Remark 4.4(i))**: for proper, lower semicontinuous `g : EuclideanSpace ℝ (Fin n) → EReal` with
convex real epigraph and semialgebraic coordinate pullback, `TauCeti.moreauEnvelope g τ` (`0 < τ`)
satisfies `HasAbsilKLPowerAt` at every point `xBar`. -/
theorem exists_hasAbsilKLPowerAt_moreauEnvelope_of_isSemialgebraicEReal {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {τ : ℝ≥0} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ g (WithLp.toLp 2 y))) :
    ∃ M > 0, ∃ q ∈ Set.Ico 0 1,
      HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q :=
  exists_hasAbsilKLPowerAt_of_isSemialgebraicEReal
    (moreauEnvelope_contDiff_one hg hconv hlsc hτ).contDiffAt
    (isSemialgebraicEReal_moreauEnvelope hg hconv hlsc hτ hsa)

/-- **Automatic Absil KL of the Moreau envelope of a semialgebraic convex function
(Remark 4.4(i))**: for proper, lower semicontinuous `g : EuclideanSpace ℝ (Fin n) → EReal` with
convex real epigraph and semialgebraic coordinate pullback, `TauCeti.moreauEnvelope g τ` (`0 < τ`)
satisfies `HasAbsilKLAt` at every point `xBar`. -/
theorem hasAbsilKLAt_moreauEnvelope_of_isSemialgebraicEReal {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {τ : ℝ≥0} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ g (WithLp.toLp 2 y))) :
    HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar :=
  (exists_hasAbsilKLPowerAt_moreauEnvelope_of_isSemialgebraicEReal
    hg hconv hlsc hτ hsa).choose_spec.2.choose_spec.2.hasAbsilKLAt

section RelativeErrorIPPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Convergence of inexact proximal point sequences under eventual relative step error
(Remark 4.4(ii)–(iii))**: if `g : E → EReal` is proper, lower semicontinuous, and has convex real
epigraph, `0 < τ`, `x (k + 1) = p k` for all `k`, and
`‖p k - proximalMap g τ (x k)‖ ≤ ν₂ * ‖x k - p k‖` holds eventually with `ν₂ < 1 / 2`, then
either `‖x k‖ → ∞`, or `‖x k - p k‖ → 0`, every accumulation point of `x` is a global minimizer
of `g`, `x k → xBar` at any accumulation point `xBar` where `TauCeti.moreauEnvelope g τ` satisfies
`HasAbsilKLAt`, and linear/polynomial rates hold under `HasAbsilKLPowerAt`. -/
theorem inexactProximal_convergence_of_eventually_relError {g : E → EReal} {τ : ℝ≥0} {ν₂ : ℝ}
    {x p : ℕ → E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hstep : ∀ k : ℕ, x (k + 1) = p k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ᶠ k in Filter.atTop,
      ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤ ν₂ * ‖x k - p k‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      (Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → IsMinOn g Set.univ xBar) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x →
         HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  let f : E → ℝ := TauCeti.moreauEnvelope g τ
  let L : ℝ := (τ : ℝ)⁻¹
  let gSeq : ℕ → E := fun k ↦ L • (x k - p k)
  have hf_diff : Differentiable ℝ f := TauCeti.differentiable_moreauEnvelope hg hconv hlsc hτ
  have hL : 0 < L := inv_pos.2 hτ_pos
  have hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖ :=
    norm_gradient_moreauEnvelope_sub_le hg hconv hlsc hτ
  have hstep_igd : ∀ k : ℕ, x (k + 1) = x k - L⁻¹ • gSeq k := fun k ↦ by
    dsimp [gSeq, L]
    rw [hstep k, inv_inv, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul, sub_sub_cancel]
  have hrel_igd : ∀ᶠ k in Filter.atTop, ‖gSeq k - ∇ f (x k)‖ ≤ ν₂ * ‖gSeq k‖ :=
    hrel.mono fun k hk ↦ by
      dsimp [gSeq, f, L]
      rw [gradient_moreauEnvelope_eq hg hconv hlsc hτ (x k), ← smul_sub,
        show (x k - p k) - (x k - TauCeti.proximalMap g τ (x k)) =
          TauCeti.proximalMap g τ (x k) - p k by abel,
        norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev]
      calc (τ : ℝ)⁻¹ * ‖p k - TauCeti.proximalMap g τ (x k)‖
          ≤ (τ : ℝ)⁻¹ * (ν₂ * ‖x k - p k‖) :=
            mul_le_mul_of_nonneg_left hk (inv_pos.2 hτ_pos).le
        _ = ν₂ * ((τ : ℝ)⁻¹ * ‖x k - p k‖) := by ring
  rcases inexactGradient_convergence_of_eventually_relError hf_diff hL hlip hstep_igd hν₂ hrel_igd
    with hdiv | ⟨⟨hgrad_zero, hg_zero⟩, hkl_conv, hkl_rates⟩
  · exact Or.inl hdiv
  · right
    have hstep_zero : Tendsto (fun k ↦ ‖x k - p k‖) atTop (𝓝 0) := by
      have hg_norm : Tendsto (fun k ↦ ‖gSeq k‖) atTop (𝓝 0) := by simpa using hg_zero.norm
      have hmul : Tendsto (fun k ↦ (τ : ℝ) * ‖gSeq k‖) atTop (𝓝 0) := by
        simpa using hg_norm.const_mul (τ : ℝ)
      refine hmul.congr fun k ↦ ?_
      dsimp [gSeq, L]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, ← mul_assoc,
        mul_inv_cancel₀ hτ_pos.ne', one_mul]
    refine ⟨hstep_zero, ?_, hkl_conv, fun xBar M q hacc hM hq hKL ↦
      ⟨fun hq₁ ↦ (hkl_rates xBar M q hacc hM hq hKL).1 hq₁ |>.1,
       fun hq₂ ↦ (hkl_rates xBar M q hacc hM hq hKL).2 hq₂ |>.1⟩⟩
    intro xBar hacc
    exact isMinOn_of_isStationaryPoint_moreauEnvelope hg hconv hlsc hτ
      (isStationaryPoint_of_mapClusterPt_of_tendsto_gradient_zero hlip hacc hgrad_zero)

/-- **Convergence under global relative step error
`‖p k - proximalMap g τ (x k)‖ ≤ ν₂ * ‖x k - p k‖` with `ν₂ < 1 / 2` (Remark 4.4(ii))**. -/
theorem inexactProximal_convergence_of_relError {g : E → EReal} {τ : ℝ≥0} {ν₂ : ℝ} {x p : ℕ → E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hstep : ∀ k : ℕ, x (k + 1) = p k) (hν₂ : ν₂ < 1 / 2)
    (hrel : ∀ k : ℕ, ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤ ν₂ * ‖x k - p k‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      (Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → IsMinOn g Set.univ xBar) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x →
         HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) :=
  inexactProximal_convergence_of_eventually_relError hg hconv hlsc hτ hstep hν₂
    (Eventually.of_forall hrel)

/-- **Convergence under exact proximal residual error
`‖p k - proximalMap g τ (x k)‖ ≤ ν₁ * ‖x k - proximalMap g τ (x k)‖` with `ν₁ < 1 / 3`
(Remark 4.4(ii))**. -/
theorem inexactProximal_convergence_of_gradRelError {g : E → EReal} {τ : ℝ≥0} {ν₁ : ℝ} {x p : ℕ → E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hstep : ∀ k : ℕ, x (k + 1) = p k) (hν₁ : ν₁ < 1 / 3)
    (hrel : ∀ k : ℕ,
      ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤ ν₁ * ‖x k - TauCeti.proximalMap g τ (x k)‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      (Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → IsMinOn g Set.univ xBar) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x →
         HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hnorm_id : ∀ k : ℕ,
      ‖(τ : ℝ)⁻¹ • (x k - p k) - ∇ (TauCeti.moreauEnvelope g τ) (x k)‖ =
        (τ : ℝ)⁻¹ * ‖p k - TauCeti.proximalMap g τ (x k)‖ := fun k ↦ by
    rw [gradient_moreauEnvelope_eq hg hconv hlsc hτ (x k), ← smul_sub,
      show (x k - p k) - (x k - TauCeti.proximalMap g τ (x k)) =
        TauCeti.proximalMap g τ (x k) - p k by abel,
      norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le, norm_sub_rev]
  rcases le_or_gt 0 ν₁ with hν₁_nn | hν₁_neg
  · have hν₁_mem : ν₁ ∈ Set.Ico 0 (1 / 3) := ⟨hν₁_nn, hν₁⟩
    let f : E → ℝ := TauCeti.moreauEnvelope g τ
    let L : ℝ := (τ : ℝ)⁻¹
    let gSeq : ℕ → E := fun k ↦ L • (x k - p k)
    have hrel_grad : ∀ k : ℕ, ‖gSeq k - ∇ f (x k)‖ ≤ ν₁ * ‖∇ f (x k)‖ := fun k ↦ by
      dsimp [gSeq, f, L]
      rw [hnorm_id k, gradient_moreauEnvelope_eq hg hconv hlsc hτ (x k),
        norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le]
      calc (τ : ℝ)⁻¹ * ‖p k - TauCeti.proximalMap g τ (x k)‖
          ≤ (τ : ℝ)⁻¹ * (ν₁ * ‖x k - TauCeti.proximalMap g τ (x k)‖) :=
            mul_le_mul_of_nonneg_left (hrel k) (inv_pos.2 hτ_pos).le
        _ = ν₁ * ((τ : ℝ)⁻¹ * ‖x k - TauCeti.proximalMap g τ (x k)‖) := by ring
    have hbridge := norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient hν₁_mem (hrel_grad 0)
    refine inexactProximal_convergence_of_relError hg hconv hlsc hτ hstep hbridge.1.2 fun k ↦ ?_
    have hk := (norm_sub_gradient_le_div_mul_norm_of_le_mul_norm_gradient hν₁_mem (hrel_grad k)).2
    dsimp [gSeq, f, L] at hk
    rw [hnorm_id k, norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le] at hk
    have hk' : (τ : ℝ)⁻¹ * ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤
        (τ : ℝ)⁻¹ * (ν₁ / (1 - ν₁) * ‖x k - p k‖) := hk.trans_eq (by ring)
    exact (mul_le_mul_iff_of_pos_left (inv_pos.2 hτ_pos)).1 hk'
  · have hfix : ∀ k : ℕ, TauCeti.proximalMap g τ (x k) = x k ∧ p k = x k := fun k ↦ by
      have hk := hrel k
      have h0_prox : ‖x k - TauCeti.proximalMap g τ (x k)‖ = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hlt := mul_neg_of_neg_of_pos hν₁_neg hpos
        linarith [norm_nonneg (p k - TauCeti.proximalMap g τ (x k))]
      have h0_p : ‖p k - TauCeti.proximalMap g τ (x k)‖ = 0 :=
        le_antisymm (hk.trans (mul_nonpos_of_nonpos_of_nonneg hν₁_neg.le (norm_nonneg _)))
          (norm_nonneg _)
      have hprox_eq : TauCeti.proximalMap g τ (x k) = x k :=
        (sub_eq_zero.1 (norm_eq_zero.1 h0_prox)).symm
      exact ⟨hprox_eq, (sub_eq_zero.1 (norm_eq_zero.1 h0_p)).trans hprox_eq⟩
    have hx_const : ∀ k : ℕ, x k = x 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [hstep k, (hfix k).2, ih]
    have hcluster_eq : ∀ {xBar : E}, MapClusterPt xBar Filter.atTop x → xBar = x 0 := by
      intro xBar hacc
      have hconst : x = fun _ ↦ x 0 := funext hx_const
      rw [hconst] at hacc
      exact (tendsto_nhds_unique
        (tendsto_const_nhds (x := x 0)) hacc.tendsto_subseq.choose_spec.2).symm
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds.congr fun k ↦ by rw [(hfix k).2, sub_self, norm_zero]
    · intro xBar hacc
      rw [hcluster_eq hacc, ← TauCeti.proximalMap_eq_self_iff_isMinOn hg hconv hlsc hτ (x 0)]
      exact (hfix 0).1
    · intro xBar hacc _
      rw [hcluster_eq hacc]
      exact tendsto_const_nhds.congr fun k ↦ (hx_const k).symm
    · intro xBar M q hacc _ _ _
      refine ⟨fun _ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, 0, fun k _ ↦ ?_⟩,
        fun _ ↦ Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_)⟩
      · rw [hx_const k, hcluster_eq hacc, dist_self]; positivity
      · rw [hx_const k, hcluster_eq hacc, sub_self, norm_zero, one_mul, norm_zero]
        exact norm_nonneg ((k : ℝ) ^ (-((1 - q) / (2 * q - 1))))

/-- **Convergence of Rockafellar's inexact proximal point scheme `(B)` with summable relative
error (Remark 4.4(iii))**: if `g : E → EReal` is proper, lower semicontinuous, and has convex real
epigraph, `0 < τ`, `x (k + 1) = p k`, and
`‖p k - proximalMap g τ (x k)‖ ≤ δ k * ‖x k - p k‖` for all `k` with `0 ≤ δ k` and `Summable δ`,
then `δ k → 0`, so `δ k < 1 / 4 < 1 / 2` eventually and all global convergence, optimality, and
`KL` rate assertions follow from `inexactProximal_convergence_of_eventually_relError`. -/
theorem inexactProximal_convergence_of_summable_relError {g : E → EReal} {τ : ℝ≥0} {δ : ℕ → ℝ}
    {x p : ℕ → E}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hτ : 0 < τ)
    (hstep : ∀ k : ℕ, x (k + 1) = p k) (hδ_nn : ∀ k : ℕ, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hrel : ∀ k : ℕ, ‖p k - TauCeti.proximalMap g τ (x k)‖ ≤ δ k * ‖x k - p k‖) :
    Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop ∨
      (Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x → IsMinOn g Set.univ xBar) ∧
       (∀ xBar : E, MapClusterPt xBar Filter.atTop x →
         HasAbsilKLAt (TauCeti.moreauEnvelope g τ) xBar →
         Tendsto x Filter.atTop (𝓝 xBar)) ∧
       (∀ (xBar : E) (M q : ℝ), MapClusterPt xBar Filter.atTop x → 0 < M → q ∈ Set.Ioo 0 1 →
         HasAbsilKLPowerAt (TauCeti.moreauEnvelope g τ) xBar M q →
           (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
           (q ∈ Set.Ioo (1 / 2) 1 →
             ((fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
               (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))))))) := by
  have hev_lt : ∀ᶠ k in Filter.atTop, δ k < 1 / 4 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_sum.tendsto_atTop_zero (1 / 4) (by norm_num)
    exact eventually_atTop.2 ⟨N, fun k hk ↦ by
      have hdk := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn k)] at hdk⟩
  exact inexactProximal_convergence_of_eventually_relError hg hconv hlsc hτ hstep (by norm_num)
    (hev_lt.mono fun k hk ↦ (hrel k).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)))

end RelativeErrorIPPM

end RemarkExtensions

/-! ### Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section Benchmark

/-- Concrete non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: driving `gippmState`
constructively on `g(y) = ‖y‖ ^ 2 / 2` (`τ = 1`, `θ = 1 / 2`, `μ = 4 > 2`, `x₀ = (1, 0)`,
`ε₀ = 1`) produces a genuine `IsGIPPMSequence` whose iterates satisfy `0 ∉ ∂g(x k)`, whose
error tolerances decay monotonically `ε_k ↓ 0`, whose steps satisfy `‖x k - p k‖ → 0`, and whose
iterates converge R-linearly to the global minimizer `0` (`IsMinOn g Set.univ 0`). -/
theorem exists_euclidean_gippm_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (x p : ℕ → EuclideanSpace ℝ (Fin 2)) (ε : ℕ → ℝ) (iSeq : ℕ → ℕ),
      TauCeti.IsProper g ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | g q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧
      IsGIPPMSequence g 1 (1 / 2) 4 x p ε iSeq ∧
      (∀ k, (0 : EuclideanSpace ℝ (Fin 2)) ∉
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g (x k)) ∧
      IsMinOn g Set.univ 0 ∧
      Antitone ε ∧ Tendsto ε Filter.atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x k - p k‖) Filter.atTop (𝓝 0) ∧
      ConvergesRLinearlyTo x 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_half_norm_sq
  have hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | g q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_half_norm_sq
  have hg_lsc : LowerSemicontinuous g := TauCeti.lowerSemicontinuous_half_norm_sq
  have hprox_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.proximalMap g 1 y = (1 / 2 : ℝ) • y := fun y ↦ by
    simp [g, one_add_one_eq_two]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hmin0 : IsMinOn g Set.univ 0 := by
    rw [← TauCeti.proximalMap_eq_self_iff_isMinOn hg_prop hg_conv hg_lsc zero_lt_one]
    simp [hprox_eq]
  have hsub_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y ↔ y = 0 := fun y ↦ by
    rw [← TauCeti.proximalMap_eq_self_iff_zero_mem_subdifferential hg_prop hg_conv hg_lsc
      zero_lt_one, hprox_eq]
    refine ⟨fun h ↦ (smul_eq_zero.1 (by rw [sub_smul, one_smul, h, sub_self] :
      ((1 / 2 : ℝ) - 1) • y = 0)).resolve_left (by norm_num), fun h ↦ by simp [h]⟩
  have hx₀_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g x₀ := by
    rw [hsub_iff]; intro h0; have := congrArg norm h0; simp [hx₀_norm] at this
  let approx : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y _ ↦ (1 / 2 : ℝ) • y
  have happrox : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ δ > 0,
      ‖approx y δ - TauCeti.proximalMap g 1 y‖ ≤ δ := fun y δ hδ ↦ by
    simp [approx, hprox_eq, hδ.le]
  have hstep_bounds : ∀ {x_k p_k : EuclideanSpace ℝ (Fin 2)} {ε_k : ℝ} {i_k : ℕ},
      IsGIPPMStepAccept g 1 (1 / 2) 4 ε_k x_k p_k i_k →
        (1 / 3 : ℝ) * ‖x_k‖ ≤ ‖p_k‖ ∧ ‖p_k‖ ≤ (2 / 3 : ℝ) * ‖x_k‖ := by
    intro x_k p_k ε_k i_k hacc
    rw [isGIPPMStepAccept_iff, hprox_eq] at hacc
    simp only [NNReal.coe_one, one_mul] at hacc
    have hhalf : ‖(1 / 2 : ℝ) • x_k‖ = (1 / 2 : ℝ) * ‖x_k‖ := by rw [norm_smul]; norm_num
    have hhalf_sub : ‖x_k - (1 / 2 : ℝ) • x_k‖ = (1 / 2 : ℝ) * ‖x_k‖ := by
      rw [show x_k - (1 / 2 : ℝ) • x_k = (1 / 2 : ℝ) • x_k by module, hhalf]
    have htri_step : ‖x_k - p_k‖ ≤ ‖x_k - (1 / 2 : ℝ) • x_k‖ + ‖p_k - (1 / 2 : ℝ) • x_k‖ := by
      rw [norm_sub_rev p_k ((1 / 2 : ℝ) • x_k)]
      simpa only [sub_add_sub_cancel] using
        norm_add_le (x_k - (1 / 2 : ℝ) • x_k) ((1 / 2 : ℝ) • x_k - p_k)
    have herr_le : ‖p_k - (1 / 2 : ℝ) • x_k‖ ≤ (1 / 6 : ℝ) * ‖x_k‖ := by linarith
    have hlow : (1 / 3 : ℝ) * ‖x_k‖ ≤ ‖p_k‖ := by
      have htri : ‖(1 / 2 : ℝ) • x_k‖ ≤ ‖p_k‖ + ‖p_k - (1 / 2 : ℝ) • x_k‖ := by
        rw [norm_sub_rev p_k ((1 / 2 : ℝ) • x_k)]
        simpa only [add_sub_cancel] using norm_add_le p_k ((1 / 2 : ℝ) • x_k - p_k)
      linarith
    have hupp : ‖p_k‖ ≤ (2 / 3 : ℝ) * ‖x_k‖ := by
      have htri : ‖p_k‖ ≤ ‖(1 / 2 : ℝ) • x_k‖ + ‖p_k - (1 / 2 : ℝ) • x_k‖ := by
        simpa only [add_sub_cancel] using norm_add_le ((1 / 2 : ℝ) • x_k) (p_k - (1 / 2 : ℝ) • x_k)
      linarith
    exact ⟨hlow, hupp⟩
  obtain ⟨x, p, ε, iSeq, hx0, _, _, hgp⟩ :=
    exists_isGIPPMSequence_of_step_invariant (θ := 1 / 2) hg_prop hg_conv hg_lsc zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num : (1 : ℝ) < 4) zero_lt_one happrox hx₀_sub
      (fun {x_k p_k _ _} hacc ↦ by
        have hx_ne : x_k ≠ 0 := by
          intro h0
          rw [isGIPPMStepAccept_iff, h0, hprox_eq] at hacc
          simp only [NNReal.coe_one, one_mul, smul_zero, sub_zero, zero_sub, norm_neg] at hacc
          linarith [norm_nonneg p_k, hacc.1, hacc.2]
        have hx_pos : 0 < ‖x_k‖ := norm_pos_iff.2 hx_ne
        rw [hsub_iff]
        exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hstep_bounds hacc).1))
  have hx_decay : ∀ k : ℕ, ‖x k‖ ≤ (2 / 3 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hx0, hx₀_norm]
    | succ k ih =>
      rw [(hgp.2.2.2 k).2.1]
      exact ((hstep_bounds (hgp.2.2.2 k).1).2.trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (pow_succ' _ _).symm
  have hx_tendsto : Tendsto x Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ by simp) (fun k ↦ by simpa using hx_decay k)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hacc : MapClusterPt 0 Filter.atTop x := hx_tendsto.mapClusterPt
  have hpow : HasAbsilKLPowerAt (TauCeti.moreauEnvelope g 1) 0 (1 / 2) (1 / 2) := by
    have henv : TauCeti.moreauEnvelope g 1 = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 4 := by
      ext y; dsimp [g]; rw [TauCeti.moreauEnvelope_half_norm_sq]; norm_num
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2),
        ∇ (TauCeti.moreauEnvelope g 1) y = (1 / 2 : ℝ) • y := fun y ↦ by
      rw [gradient_moreauEnvelope_eq hg_prop hg_conv hg_lsc zero_lt_one y, hprox_eq]
      simp only [NNReal.coe_one, inv_one, one_smul]; module
    rw [hasAbsilKLPowerAt_iff_exists_nhds (by norm_num) ⟨by norm_num, by norm_num⟩]
    refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, fun y _ _ _ ↦ ?_⟩
    rw [hgrad, henv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow]
    simp only [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    have hsqrt : Real.sqrt (‖y‖ ^ 2 / 4) = (1 / 2 : ℝ) * ‖y‖ := by
      rw [show ‖y‖ ^ 2 / 4 = ((1 / 2 : ℝ) * ‖y‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith [Real.sqrt_nonneg (‖y‖ ^ 2 / 4)]
  obtain ⟨hanti, hε_zero, hstep_zero⟩ :=
    gippm_tendsto_step_and_error_zero hg_prop hg_conv hg_lsc hgp (by norm_num)
      (not_tendsto_norm_atTop_of_mapClusterPt hacc)
  have hx_lin : ConvergesRLinearlyTo x 0 :=
    (gippm_rates_of_hasAbsilKLPowerAt hg_prop hg_conv hg_lsc hgp (by norm_num) hacc
      (by norm_num) ⟨by norm_num, by norm_num⟩ hpow).1 ⟨by norm_num, le_rfl⟩
  exact ⟨g, x, p, ε, iSeq, hg_prop, hg_conv, hg_lsc, hgp,
    hgp.not_zero_mem_subdifferential hg_prop hg_conv hg_lsc, hmin0, hanti, hε_zero,
    hstep_zero, hx_lin⟩

end Benchmark

end Papers.arxiv_2303_08785

end
