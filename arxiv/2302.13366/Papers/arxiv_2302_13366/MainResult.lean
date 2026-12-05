module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Bakiev, A. A. Kon'kov, "On the
   existence of solutions of the Dirichlet problem for $p$-Laplacian on Riemannian manifolds",
   arXiv:2302.13366 (v1), https://arxiv.org/abs/2302.13366. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13366.Necessity
public import Papers.arxiv_2302_13366.Sufficiency
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem 2.1: Criterion for Existence of Solutions to the `p`-Laplacian Dirichlet Problem

This module assembles the necessity (`Papers.«arxiv-2302.13366».Necessity`) and sufficiency
(`Papers.«arxiv-2302.13366».Sufficiency`) directions of **Theorem 2.1** (`\label{t2.1}`) from
S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions of the Dirichlet problem for
`p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`), and verifies non-vacuity of the
joint hypotheses on the compact flat Euclidean closed unit ball
`TauCeti.Manifold.FlatClosedBall n`.

## Main declarations

* `Papers.«arxiv-2302.13366».exists_isDirichletPLaplaceSolution_iff`: **Theorem 2.1**
  (`\label{t2.1}`): for `1 < p` and `(h, gh) ∈ W_{p, loc}^1(M)` on a connected second-countable
  Hausdorff smooth Riemannian `(n + 1)`-manifold with boundary `M`, the Dirichlet problem
  (1.1)–(1.3) for the `p`-Laplacian with bounded Dirichlet integral has a solution `(u, gu)` if and
  only if there exists `(w, gw) ∈ ℌ` (`MemNeumannHarmonicSpace p w gw`) such that
  `manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤`.
* `Papers.«arxiv-2302.13366».exists_isDirichletPLaplaceSolution_flatClosedBall`: non-vacuity
  witness on the genuine Riemannian manifold with boundary `TauCeti.Manifold.FlatClosedBall n`
  showing that for every `n : ℕ`, `p > 1`, and smooth boundary data `h` on `FlatClosedBall n`, all
  hypotheses of Theorem 2.1 hold simultaneously and both sides of the equivalence are realized.

## Source correspondence

* `main.tex`:
  * Theorem 2.1 (`\label{t2.1}`, lines 358–367):
    `exists_isDirichletPLaplaceSolution_iff`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold

namespace Papers.arxiv_2302_13366

/-! ### 1. Theorem 2.1 (`\label{t2.1}`) -/

section MainTheorem

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instIsManifoldOne : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

/-- **Theorem 2.1** (`\label{t2.1}`, `main.tex:358–367`): Criterion for the existence of a solution
of the Dirichlet problem (1.1)–(1.3) for the `p`-Laplacian with bounded Dirichlet integral on a
Riemannian manifold with boundary `M`.

For `1 < p` and boundary data `(h, gh) ∈ W_{p, loc}^1(M)`, Problem (1.1)–(1.3) admits a solution
`(u, gu)` if and only if there exists `(w, gw) ∈ ℌ` (`MemNeumannHarmonicSpace p w gw`) such that
the relative `p`-capacity `cap_{h - w}(∂M, M)` is finite (`\eqref{t2.1.1}`). -/
theorem exists_isDirichletPLaplaceSolution_iff
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) {h : M → ℝ}
    {gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hh : HasWeakMGradientLoc p h gh) :
    (∃ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      IsDirichletPLaplaceSolution p h gh u gu) ↔
    ∃ (w : M → ℝ) (gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemNeumannHarmonicSpace p w gw ∧
      manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤ :=
  ⟨fun ⟨_, _, hu⟩ ↦
    exists_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top_of_isDirichletPLaplaceSolution
      hp hh hu,
   fun ⟨_, _, hw, hcap⟩ ↦
    exists_isDirichletPLaplaceSolution_of_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top
      hp hh hw hcap⟩

end MainTheorem

/-! ### 2. Non-Vacuity Witness on the Flat Closed Unit Ball -/

section FlatClosedBallWitness

local instance instIsManifoldOneFlatClosedBall (n : ℕ) :
    IsManifold (𝓡∂ (n + 1)) 1 (FlatClosedBall n) :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsContinuousRiemannianBundleFlatClosedBall (n : ℕ) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : FlatClosedBall n ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

/-- Concrete intended-domain witness for **Theorem 2.1** on the compact smooth Riemannian
`(n + 1)`-manifold with boundary `TauCeti.Manifold.FlatClosedBall n`: its boundary and interior are
both nonempty, every smooth function `h` on `FlatClosedBall n` belongs to `W_{p, loc}^1`, the zero
pair `(0, 0)` belongs to `ℌ` with finite boundary relative capacity
`cap_h(∂B, B) < ⊤`, and Problem (1.1)–(1.3) admits a solution `(u, gu)`. -/
theorem exists_isDirichletPLaplaceSolution_flatClosedBall (n : ℕ) {p : ℝ} (hp : 1 < p)
    {h : FlatClosedBall n → ℝ}
    (hh_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ h) :
    ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)).Nonempty ∧
    ((𝓡∂ (n + 1)).interior (FlatClosedBall n)).Nonempty ∧
    HasWeakMGradientLoc (n := n) p h (mgradient (𝓡∂ (n + 1)) h) ∧
    (∃ (w : FlatClosedBall n → ℝ)
        (gw : (x : FlatClosedBall n) → TangentSpace (𝓡∂ (n + 1)) x),
      MemNeumannHarmonicSpace (n := n) p w gw ∧
      manifoldRelCapacity (n := n) p (h - w) (mgradient (𝓡∂ (n + 1)) h - gw)
        ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) < ⊤) ∧
    (∃ (u : FlatClosedBall n → ℝ)
        (gu : (x : FlatClosedBall n) → TangentSpace (𝓡∂ (n + 1)) x),
      IsDirichletPLaplaceSolution (n := n) p h (mgradient (𝓡∂ (n + 1)) h) u gu) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh_loc : HasWeakMGradientLoc (n := n) p h (mgradient (𝓡∂ (n + 1)) h) :=
    HasWeakMGradientLoc.of_contMDiff hp0 hh_sm
  have h0_neum : MemNeumannHarmonicSpace (n := n) (M := FlatClosedBall n) p 0 0 := by
    rw [memNeumannHarmonicSpace_iff, isWeakPLaplaceNeumannSolution_iff,
      hasBoundedDirichletIntegral_iff]
    refine ⟨⟨HasWeakMGradientLoc.zero p hp0, fun φ _ ↦ ?_⟩, ?_⟩
    · simp [TauCeti.PDE.pLaplaceVec_zero, integral_zero]
    · exact (MemLp.zero : MemLp (0 : FlatClosedBall n → ℝ) (ENNReal.ofReal p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n))).ae_eq
        (Eventually.of_forall fun _ ↦ by simp)
  have hh_supp : IsSmoothCompactSupportOn (n := n) (M := FlatClosedBall n) univ h :=
    isSmoothCompactSupportOn_iff.mpr ⟨hh_sm, HasCompactSupport.of_compactSpace h, subset_univ _⟩
  have hh_w1p0 : MemW1pZeroOn (n := n) (M := FlatClosedBall n)
      p univ h (mgradient (𝓡∂ (n + 1)) h) :=
    MemW1pZeroOn.of_isSmoothCompactSupportOn hp0 hh_supp
  have hcap_le :
      manifoldRelCapacity (n := n) p (h - 0) (mgradient (𝓡∂ (n + 1)) h - 0)
        ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) ≤
      ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) h x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n))) := by
    rw [manifoldRelCapacity_def, relCapacity_def]
    refine iSup₂_le fun K _ ↦ iSup_le fun _ ↦ ?_
    rw [compactRelCapacity_def]
    have htr : EqOnCompactTrace (n := n) p K h (mgradient (𝓡∂ (n + 1)) h)
        (h - 0) (mgradient (𝓡∂ (n + 1)) h - 0) := by
      simpa only [sub_zero] using EqOnCompactTrace.refl hp0 K h (mgradient (𝓡∂ (n + 1)) h)
    exact iInf₂_le_of_le h (mgradient (𝓡∂ (n + 1)) h)
      (iInf₂_le_of_le hh_w1p0 htr (by rw [setIntegral_univ]))
  have hcap_lt :
      manifoldRelCapacity (n := n) p (h - 0) (mgradient (𝓡∂ (n + 1)) h - 0)
        ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) < ⊤ :=
    hcap_le.trans_lt ENNReal.ofReal_lt_top
  have hrhs :
      ∃ (w : FlatClosedBall n → ℝ)
        (gw : (x : FlatClosedBall n) → TangentSpace (𝓡∂ (n + 1)) x),
      MemNeumannHarmonicSpace (n := n) p w gw ∧
      manifoldRelCapacity (n := n) p (h - w) (mgradient (𝓡∂ (n + 1)) h - gw)
        ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) < ⊤ :=
    ⟨0, 0, h0_neum, hcap_lt⟩
  exact ⟨boundary_flatClosedBall_nonempty n,
    interior_flatClosedBall_nonempty n,
    hh_loc, hrhs,
    (exists_isDirichletPLaplaceSolution_iff hp hh_loc).mpr hrhs⟩

end FlatClosedBallWitness

end Papers.arxiv_2302_13366
