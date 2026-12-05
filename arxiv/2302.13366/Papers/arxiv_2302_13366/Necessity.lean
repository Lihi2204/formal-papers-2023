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

public import Papers.arxiv_2302_13366.TraceAndCapacity
public import Papers.arxiv_2302_13366.Poincare
public import Papers.arxiv_2302_13366.Variational

import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Theorem 2.1 (Necessity): Solvability Implies Finite Relative `p`-Capacity

This module formalizes the necessity direction of Theorem 2.1 (`\label{t2.1}`,
`main.tex:426–924`) of S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions of the
Dirichlet problem for `p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`):

If the Dirichlet problem (1.1)–(1.3) for the `p`-Laplacian (`1 < p`) on a connected Riemannian
manifold `M` with boundary data `(h, gh) ∈ W_{p, loc}^1(M)` admits a solution `(u, gu)` with
bounded Dirichlet integral, then there exists a Neumann `p`-harmonic function `(w, gw) ∈ ℌ`
(`MemNeumannHarmonicSpace p w gw`) such that
`manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤`.

## Main declaration

Inside `namespace Papers.«arxiv-2302.13366»`:

* `exists_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top_of_isDirichletPLaplaceSolution`:
  the necessity implication of Theorem 2.1 (`\label{t2.1}`).

## Source correspondence

* `main.tex`, Section 2, Proof of Theorem 2.1 (Necessity,
  lines 426–924), including Equations `\eqref{pt2.1.1}`–`\eqref{pt2.1.7}`.
-/

public section

noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instIsManifoldOneNecessity : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsContinuousRiemannianBundleNecessity :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Smooth Gradient Arithmetic and `L^p` Norm Continuity Helpers -/

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma mgradient_sub_of_contMDiff {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ g) :
    mgradient (𝓡∂ (n + 1)) (f - g) =
      mgradient (𝓡∂ (n + 1)) f - mgradient (𝓡∂ (n + 1)) g := by
  have hneg : -g = (-1 : ℝ) • g := by ext x; simp
  have hsm_neg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (-g) := by
    rw [hneg]
    change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ((fun _ : M ↦ (-1 : ℝ)) * g)
    exact contMDiff_const.mul hg
  have hmd_f := (hf.of_le (by decide)).mdifferentiable one_ne_zero
  have hmd_neg := (hsm_neg.of_le (by decide)).mdifferentiable one_ne_zero
  rw [sub_eq_add_neg, mgradient_add hmd_f hmd_neg, hneg, mgradient_smul,
    neg_one_smul, ← sub_eq_add_neg]

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma mgradient_eq_zero_of_notMem_tsupport {ψ : M → ℝ} {x : M}
    (hx : x ∉ tsupport ψ) : mgradient (𝓡∂ (n + 1)) ψ x = 0 :=
  mgradient_eq_zero_iff.mpr <|
    (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans mvfderiv_zero

private lemma memLp_globalBorelFrame [LindelofSpace M] {p : ℝ} {μ : Measure M}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) μ)
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) (ENNReal.ofReal p) μ := by
  refine hg_lp.of_le hg_meas (Eventually.of_forall fun x ↦ ?_)
  rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]

private lemma memLp_norm_of_memLp_globalBorelFrame [LindelofSpace M] {p : ℝ} {μ : Measure M}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hF : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) μ := by
  refine hF.norm.ae_eq (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [LinearIsometryEquiv.norm_map]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [BorelSpace M] in
private lemma integrable_norm_rpow_of_memLp {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ ‖g x‖ ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h0 := hg_lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h0
  exact h0.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (norm_nonneg (g x))])

private lemma memLp_norm_mgradient_of_isSmoothCompactSupport [LindelofSpace M] (p : ℝ)
    {φ : M → ℝ} (hφ : IsSmoothCompactSupport (n := n) φ) :
    MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφs, hφc⟩
  have hg_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    continuous_norm_mgradient (hφs.of_le (by decide))
  have hg_c : HasCompactSupport (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    hφc.mono' fun x hx ↦ by_contra fun hnot ↦
      hx (by simp [mgradient_eq_zero_of_notMem_tsupport hnot])
  exact hg_cont.memLp_of_hasCompactSupport hg_c

private lemma aestronglyMeasurable_mgradient_of_isSmoothCompactSupport [LindelofSpace M]
    {φ : M → ℝ} (hφ : IsSmoothCompactSupport (n := n) φ) :
    AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) φ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  aestronglyMeasurable_globalBorelFrame_mgradient
    ((isSmoothCompactSupport_iff.mp hφ).1.of_le (by decide))
    (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)

/-- Continuity of the `p`-Dirichlet distance `∫_M ‖g₀ - g_m‖^p dV` when `g_m → r` in `L^p(M)`. -/
private lemma tendsto_integral_norm_sub_rpow_of_tendsto [LindelofSpace M] {p : ℝ} (hp : 1 < p)
    {g₀ r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg₀_lp : MemLp (fun x ↦ ‖g₀ x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg₀_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₀ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_lp : MemLp (fun x ↦ ‖r x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hSeq_lp : ∀ m, MemLp (fun x ↦ ‖gSeq m x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hSeq_meas : ∀ m, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq m x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv : Tendsto (fun m ↦ ∫ x, ‖gSeq m x - r x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, ‖g₀ x - gSeq m x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
      atTop (𝓝 (∫ x, ‖g₀ x - r x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
  let _ := TauCeti.Manifold.fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hF₀ := memLp_globalBorelFrame hg₀_meas hg₀_lp
  have hFr := memLp_globalBorelFrame hr_meas hr_lp
  have hFm (m : ℕ) := memLp_globalBorelFrame (hSeq_meas m) (hSeq_lp m)
  let L₀ : Lp (ModelE n) pE dV := hF₀.toLp _
  let Lr : Lp (ModelE n) pE dV := hFr.toLp _
  let Lm (m : ℕ) : Lp (ModelE n) pE dV := (hFm m).toLp _
  have hnorm_sub {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
      (h₁ : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₁ x)) pE dV)
      (h₂ : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₂ x)) pE dV) :
      ‖h₁.toLp _ - h₂.toLp _‖ ^ p = ∫ x, ‖g₁ x - g₂ x‖ ^ p ∂dV := by
    have h0 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
      (h₁.toLp _ - h₂.toLp _)
    simp only [pE, ENNReal.toReal_ofReal hp0.le] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h₁.toLp _) (h₂.toLp _), h₁.coeFn_toLp, h₂.coeFn_toLp]
      with x hsub hx₁ hx₂
    change ‖(↑(h₁.toLp _ - h₂.toLp _) : M → ModelE n) x‖ ^ p = ‖g₁ x - g₂ x‖ ^ p
    rw [hsub, Pi.sub_apply, hx₁, hx₂, ← map_sub, LinearIsometryEquiv.norm_map]
  have hLm_tendsto : Tendsto Lm atTop (𝓝 Lr) := by
    have hpow : Tendsto (fun m ↦ ‖Lm m - Lr‖ ^ p) atTop (𝓝 0) :=
      hconv.congr fun m ↦ (hnorm_sub (hFm m) hFr).symm
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by positivity))
    have h1 := hcont.tendsto.comp hpow
    rw [Real.zero_rpow (by positivity)] at h1
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (h1.congr fun m ↦ ?_)
    simp only [Function.comp_apply, one_div]
    exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
  have hdiff : Tendsto (fun m ↦ ‖L₀ - Lm m‖ ^ p) atTop (𝓝 (‖L₀ - Lr‖ ^ p)) :=
    ((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hp0.le).tendsto _
      |>.comp hLm_tendsto
  rw [← hnorm_sub hF₀ hFr]
  exact hdiff.congr fun m ↦ hnorm_sub hF₀ (hFm m)

/-- Continuity of the `p`-Dirichlet norm `∫_M ‖g_m‖^p dV` when `g_m → r` in `L^p(M)`. -/
private lemma tendsto_integral_norm_rpow_of_tendsto [LindelofSpace M] {p : ℝ} (hp : 1 < p)
    {r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hr_lp : MemLp (fun x ↦ ‖r x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hSeq_lp : ∀ m, MemLp (fun x ↦ ‖gSeq m x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hSeq_meas : ∀ m, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq m x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv : Tendsto (fun m ↦ ∫ x, ‖gSeq m x - r x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, ‖gSeq m x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
      atTop (𝓝 (∫ x, ‖r x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  let g0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := 0
  have h0_lp : MemLp (fun x : M ↦ ‖g0 x‖) (ENNReal.ofReal p) dV :=
    (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p) dV).ae_eq
      (Eventually.of_forall fun _ ↦ norm_zero.symm)
  have h0_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g0 x)) dV :=
    (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : M → ModelE n) dV).congr
      (Eventually.of_forall fun _ ↦ by simp [g0])
  have h1 := tendsto_integral_norm_sub_rpow_of_tendsto hp h0_lp h0_meas
    hr_lp hr_meas hSeq_lp hSeq_meas hconv
  simpa [g0] using h1

/-! ### 2. Common Completion Lemma (`main.tex:520–644` and `864–924`) -/

/-- Common completion argument used in both Case 1 (bounded means) and Case 2 (unbounded means) of
Theorem 2.1 (`main.tex:520–644, 864–924`): given an exhaustion `Ω` by pre-compact Lipschitz
domains, a vector field `r` minimizing `∫_M ‖(gu - r) + t • ∇φ‖^p dV` over `φ ∈ C_0^∞(M)`, and a
sequence `vSeq m ∈ C_0^∞(M)` whose gradients converge to `r` in `L^p(M)` and which is
`L^p(Ω 0)`-Cauchy, there exists `v ∈ W_{p, loc}^1(M)` with `∇v = r` such that `w := u - v ∈ ℌ` and
`cap_{h - w}(∂M) ≤ ∫_M ‖r‖^p dV < ⊤`. -/
private lemma exists_neumann_and_capacity_of_cauchy_on_omega
    [T2Space M] [SecondCountableTopology M]
    {p : ℝ} (hp : 1 < p) {h u : M → ℝ}
    {gh gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hh : HasWeakMGradientLoc p h gh)
    (hu_loc : HasWeakMGradientLoc p u gu)
    (hu_tr : HasBoundaryTrace p u gu h gh)
    (hu_dir : HasBoundedDirichletIntegral p gu)
    {Ω : ℕ → Set M}
    (hΩ : ∀ i, IsChartHalfBallUnion (n := n) (Ω i))
    (hΩ_mono : ∀ i, Ω i ⊆ Ω (i + 1))
    (hΩ_cov : (⋃ i, Ω i) = univ)
    {r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hr_dir : HasBoundedDirichletIntegral p r)
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hmin : ∀ φ : M → ℝ, IsSmoothCompactSupport (n := n) φ → ∀ t : ℝ,
      ∫ x, ‖(gu - r) x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
        ∫ x, ‖(gu - r) x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    {vSeq : ℕ → M → ℝ}
    (hvSeq : ∀ m, IsSmoothCompactSupport (n := n) (vSeq m))
    (hv_int : ∀ m, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hv_tendsto : Tendsto
      (fun m ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hcauchy₀ : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
      ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) < ε) :
    ∃ (w : M → ℝ) (gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemNeumannHarmonicSpace p w gw ∧
      manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤ := by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΩ_monotone : Monotone Ω := monotone_nat_of_le_succ hΩ_mono
  have hvSeq_sm (m : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (vSeq m) :=
    (isSmoothCompactSupport_iff.mp (hvSeq m)).1
  have hv_on (i m : ℕ) :
      HasWeakMGradientOn p (Ω i) (vSeq m) (mgradient (𝓡∂ (n + 1)) (vSeq m)) :=
    HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp0 (hΩ i).isCompact_closure (hvSeq_sm m)
  have hcauchy_all (i : ℕ) : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
      ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p ∂dV < ε := by
    obtain ⟨C_i, hC_i, hpoinc_i⟩ :=
      exists_poincare_subset_mean_le_of_isChartHalfBallUnion hp.le (hΩ i)
        (hΩ_monotone (Nat.zero_le i)) (hΩ 0).measure_ne_zero
    intro ε hε
    let B₀ : ℝ := (dV.real (Ω 0)) ^ (p - 1) + 1
    have hB₀ : 0 < B₀ := add_pos_of_nonneg_of_pos
      (Real.rpow_nonneg measureReal_nonneg (p - 1)) zero_lt_one
    let δ₁ : ℝ := ε / (2 * C_i * (2 : ℝ) ^ (p + 1))
    let δ₂ : ℝ := ε / (2 * C_i * B₀)
    have hδ₁ : 0 < δ₁ := by positivity
    have hδ₂ : 0 < δ₂ := by positivity
    obtain ⟨N₁, hN₁⟩ := (hv_tendsto.eventually (gt_mem_nhds hδ₁)).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := hcauchy₀ δ₂ hδ₂
    refine ⟨max N₁ N₂, fun m hm l hl ↦ ?_⟩
    have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
    have hl₁ : N₁ ≤ l := (le_max_left _ _).trans hl
    have hm₂ : N₂ ≤ m := (le_max_right _ _).trans hm
    have hl₂ : N₂ ≤ l := (le_max_right _ _).trans hl
    have hdiff_on : HasWeakMGradientOn p (Ω i) (vSeq m - vSeq l)
        (mgradient (𝓡∂ (n + 1)) (vSeq m) - mgradient (𝓡∂ (n + 1)) (vSeq l)) :=
      (hv_on i m).sub hp0 (hv_on i l)
    have hstep1 := hpoinc_i (vSeq m - vSeq l)
      (mgradient (𝓡∂ (n + 1)) (vSeq m) - mgradient (𝓡∂ (n + 1)) (vSeq l)) hdiff_on
    have hmean_le :
        |∫ x in Ω 0, (vSeq m x - vSeq l x) ∂dV| ^ p ≤
          B₀ * ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV := by
      have hdiff_lp₀ : MemLp (vSeq m - vSeq l) (ENNReal.ofReal p) (dV.restrict (Ω 0)) :=
        ((hv_on 0 m).sub hp0 (hv_on 0 l)).memLp_u
      calc |∫ x in Ω 0, (vSeq m x - vSeq l x) ∂dV| ^ p
          ≤ (dV.real (Ω 0)) ^ (p - 1) * ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV :=
            rpow_abs_setIntegral_le_measureReal_rpow_mul hp.le (hΩ 0).measure_lt_top hdiff_lp₀
        _ ≤ B₀ * ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV :=
            mul_le_mul_of_nonneg_right (by dsimp [B₀]; linarith)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hgrad_le :
        ∫ x in Ω i, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x -
            mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ^ p ∂dV ≤
          2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
            ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV) := by
      have hpt (x : M) :
          ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ^ p ≤
            2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
              ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p) := by
        have heq : mgradient (𝓡∂ (n + 1)) (vSeq m) x - mgradient (𝓡∂ (n + 1)) (vSeq l) x =
            (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x) +
              -(mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x) := by abel
        have htri :
            ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ≤
              ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ +
                ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ := by
          rw [heq]; simpa only [norm_neg] using norm_add_le
            (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x)
            (-(mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x))
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
      have hint_sub : IntegrableOn
          (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x -
            mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ^ p) (Ω i) dV :=
        hdiff_on.integrableOn_norm_rpow hp0
      have hdom : Integrable
          (fun x ↦ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
            ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p)) dV :=
        ((hv_int m).add (hv_int l)).const_mul (2 ^ p)
      calc ∫ x in Ω i, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x -
              mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ^ p ∂dV
          ≤ ∫ x in Ω i, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
              ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p) ∂dV :=
            integral_mono hint_sub hdom.integrableOn hpt
        _ ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
              ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p) ∂dV :=
            setIntegral_le_integral hdom
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
              ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV) := by
            rw [integral_const_mul, integral_add (hv_int m) (hv_int l)]
    have hlt₁ :
        2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV) <
        (2 : ℝ) ^ (p + 1) * δ₁ := by
      have hsum : (∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
          (∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV) < 2 * δ₁ := by
        linarith [hN₁ m hm₁, hN₁ l hl₁]
      calc 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
            ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV)
          < 2 ^ p * (2 * δ₁) := mul_lt_mul_of_pos_left hsum (by positivity)
        _ = (2 : ℝ) ^ (p + 1) * δ₁ := by rw [Real.rpow_add_one two_ne_zero p]; ring
    have hlt₂ : B₀ * ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV < B₀ * δ₂ :=
      mul_lt_mul_of_pos_left (hN₂ m hm₂ l hl₂) hB₀
    calc ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p ∂dV
        ≤ C_i * ((∫ x in Ω i, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x -
            mgradient (𝓡∂ (n + 1)) (vSeq l) x‖ ^ p ∂dV) +
          |∫ x in Ω 0, (vSeq m x - vSeq l x) ∂dV| ^ p) := hstep1
      _ ≤ C_i * (2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
            ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV) +
          B₀ * ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV) :=
          mul_le_mul_of_nonneg_left (add_le_add hgrad_le hmean_le) hC_i.le
      _ < C_i * ((2 : ℝ) ^ (p + 1) * δ₁ + B₀ * δ₂) :=
          mul_lt_mul_of_pos_left (add_lt_add hlt₁ hlt₂) hC_i
      _ = ε := by
          have hCne : C_i ≠ 0 := hC_i.ne'
          have h2ne : (2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (p + 1)).ne'
          have hBne : B₀ ≠ 0 := hB₀.ne'
          dsimp only [δ₁, δ₂]
          field_simp [hCne, h2ne, hBne]
          ring
  obtain ⟨v, hv_loc, _, _, _, hv_V⟩ :=
    exists_hasWeakMGradientLoc_of_cauchy_on_exhaustion hp
      (fun i ↦ (hΩ i).isOpen) hΩ_mono hΩ_cov hv_on hr_dir hr_meas hv_int hv_tendsto hcauchy_all
  let w : M → ℝ := u - v
  let gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := gu - r
  have hw_loc : HasWeakMGradientLoc p w gw := hu_loc.sub hp0 hv_loc
  have hgu_meas := hu_loc.aestronglyMeasurable_globalBorelFrame hp0
  have hF_gu := memLp_globalBorelFrame hgu_meas (hasBoundedDirichletIntegral_iff.mp hu_dir)
  have hF_r := memLp_globalBorelFrame hr_meas (hasBoundedDirichletIntegral_iff.mp hr_dir)
  have hF_gw : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gw x))
      (ENNReal.ofReal p) dV := by
    refine (hF_gu.sub hF_r).ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp [gw, map_sub]
  have hw_dir : HasBoundedDirichletIntegral p gw :=
    hasBoundedDirichletIntegral_iff.mpr (memLp_norm_of_memLp_globalBorelFrame hF_gw)
  have hw_neumann : MemNeumannHarmonicSpace p w gw :=
    memNeumannHarmonicSpace_of_isMin_dirichlet hp hw_loc hw_dir hmin
  have hcap_K (K : Set M) (hK : IsCompact K) (hK_bd : K ⊆ (𝓡∂ (n + 1)).boundary M) :
      compactRelCapacity p (h - w) (gh - gw) K univ ≤
        ENNReal.ofReal (∫ x, ‖r x‖ ^ p ∂dV) := by
    have htr_u : EqOnCompactTrace p K u gu h gh :=
      (hasBoundaryTrace_iff_forall_isCompact_eqOnCompactTrace hp0 hu_loc hh).mp hu_tr K hK hK_bd
    have htr_v : EqOnCompactTrace p K v r (h - w) (gh - gw) := by
      have hsub := htr_u.symm.sub hp0 (EqOnCompactTrace.refl hp0 K w gw)
      have hu_eq : u - w = v := sub_sub_cancel u v
      have hgu_eq : gu - gw = r := sub_sub_cancel gu r
      rw [hu_eq, hgu_eq] at hsub
      exact hsub.symm
    obtain ⟨W, τ, hWo, _, hKW, _, hτ_on, hτ_Icc, hτ_nhds, hτ_cl, h1_sub_τ⟩ :=
      exists_isSmoothCompactSupportOn_eq_one_nhds (n := n) hK isOpen_univ (subset_univ K)
    rcases isSmoothCompactSupportOn_iff.mp hτ_on with ⟨hτs, hτc, _⟩
    have h1_τ_s : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ 1 - τ x) :=
      (isSmoothVanishingNear_iff.mp h1_sub_τ).1
    let ψ (m : ℕ) : M → ℝ := fun x ↦ τ x * v x + (1 - τ x) * vSeq m x
    let gψ (m : ℕ) : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
      fun x ↦ (τ x • r x + v x • mgradient (𝓡∂ (n + 1)) τ x) +
        mgradient (𝓡∂ (n + 1)) ((fun y ↦ 1 - τ y) * vSeq m) x
    have hψ_w1p0 (m : ℕ) : MemW1pZeroOn p univ (ψ m) (gψ m) := by
      have hpart1 : MemW1pZeroOn p univ (fun x ↦ τ x * v x)
          (fun x ↦ τ x • r x + v x • mgradient (𝓡∂ (n + 1)) τ x) :=
        MemW1pZeroOn.of_hasWeakMGradientLoc_mul_left hp0 hv_loc hτ_on
      have hvm_on : IsSmoothCompactSupportOn (n := n) univ (vSeq m) :=
        isSmoothCompactSupportOn_univ_iff.mpr (hvSeq m)
      have hpart2 : MemW1pZeroOn p univ ((fun y ↦ 1 - τ y) * vSeq m)
          (mgradient (𝓡∂ (n + 1)) ((fun y ↦ 1 - τ y) * vSeq m)) :=
        MemW1pZeroOn.of_isSmoothCompactSupportOn hp0 (hvm_on.mul_right h1_τ_s)
      exact hpart1.add hp0 hpart2
    have hψ_tr (m : ℕ) : EqOnCompactTrace p K (ψ m) (gψ m) (h - w) (gh - gw) := by
      refine (eqOnCompactTrace_iff.mpr ⟨W, hWo, hKW, ?_⟩).trans hp0 htr_v
      refine (MemW1pZeroRel.zero (n := n) (M := M) p hp0 W K).congr_ae
        ((ae_restrict_iff' hWo.measurableSet).mpr (Eventually.of_forall fun x hxW ↦ ?_))
        ((ae_restrict_iff' hWo.measurableSet).mpr (Eventually.of_forall fun x hxW ↦ ?_))
      · dsimp only [ψ, Pi.zero_apply, Pi.sub_apply]
        rw [hτ_cl x (subset_closure hxW)]
        ring
      · dsimp only [gψ, Pi.zero_apply, Pi.sub_apply]
        have hev_τ : τ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          hτ_nhds.filter_mono (nhds_le_nhdsSet (subset_closure hxW))
        have hgrad_τ0 : mgradient (𝓡∂ (n + 1)) τ x = 0 := by
          rw [mgradient_eq_zero_iff, hev_τ.mvfderiv_eq, mvfderiv_const]
        have hev_mul : ((fun y ↦ 1 - τ y) * vSeq m) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev_τ] with y hy
          simp [hy]
        have hgrad_mul0 : mgradient (𝓡∂ (n + 1)) ((fun y ↦ 1 - τ y) * vSeq m) x = 0 := by
          rw [mgradient_eq_zero_iff, hev_mul.mvfderiv_eq, mvfderiv_zero]
        rw [hτ_cl x (subset_closure hxW), hgrad_τ0, hgrad_mul0,
          one_smul, smul_zero, add_zero, add_zero, sub_self]
    have hgψ_id (m : ℕ) (x : M) :
        gψ m x - r x =
          (1 - τ x) • (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x) +
            (v x - vSeq m x) • mgradient (𝓡∂ (n + 1)) τ x := by
      have hmd_1_τ := (h1_τ_s.of_le (by decide)).mdifferentiable one_ne_zero
      have hmd_τ := (hτs.of_le (by decide)).mdifferentiable one_ne_zero
      have hmd_vm := ((hvSeq_sm m).of_le (by decide)).mdifferentiable one_ne_zero
      have hmul := congrFun (mgradient_mul hmd_1_τ hmd_vm) x
      have hgrad_1_τ :
          mgradient (𝓡∂ (n + 1)) (fun y ↦ 1 - τ y) x = -mgradient (𝓡∂ (n + 1)) τ x := by
        have hsum := congrFun (mgradient_add hmd_1_τ hmd_τ) x
        dsimp only [Pi.add_apply] at hsum
        have hconst : ((fun y : M ↦ 1 - τ y) + τ) = fun _ : M ↦ (1 : ℝ) := by
          ext y; dsimp only [Pi.add_apply]; ring
        have h0 : mgradient (𝓡∂ (n + 1)) ((fun y : M ↦ 1 - τ y) + τ) x = 0 := by
          rw [hconst, mgradient_const]; rfl
        rw [h0] at hsum
        exact eq_neg_of_add_eq_zero_left hsum.symm
      dsimp only [gψ, Pi.add_apply, Pi.mul_apply] at hmul ⊢
      rw [hmul, hgrad_1_τ]
      simp only [sub_smul, smul_sub, smul_neg, one_smul]
      abel
    obtain ⟨L, hLc, hsupp_L, _⟩ :=
      exists_compact_between hτc isOpen_univ (subset_univ (tsupport τ))
    let V_τ : Set M := interior L
    have hVτ_o : IsOpen V_τ := isOpen_interior
    have hVτ_c : IsCompact (closure V_τ) :=
      hLc.of_isClosed_subset isClosed_closure
        ((closure_mono interior_subset).trans hLc.isClosed.closure_eq.le)
    have hgτ_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) τ x‖) :=
      continuous_norm_mgradient (hτs.of_le (by decide))
    obtain ⟨C₀, hC₀⟩ := hVτ_c.exists_bound_of_continuousOn hgτ_cont.continuousOn
    let C_τ : ℝ := max C₀ 0
    have hgτ_le (x : M) (hx : x ∈ V_τ) : ‖mgradient (𝓡∂ (n + 1)) τ x‖ ≤ C_τ := by
      have h1 := hC₀ x (subset_closure hx)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left C₀ 0)
    have hgψ_bound (m : ℕ) (x : M) :
        ‖gψ m x - r x‖ ^ p ≤
          2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
            V_τ.indicator (fun y ↦ C_τ ^ p * |vSeq m y - v y| ^ p) x) := by
      rw [hgψ_id m x]
      have h1_τ_abs : |1 - τ x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hτ_Icc x).2)]
        linarith [(hτ_Icc x).1]
      have hterm1 :
          ‖(1 - τ x) • (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x)‖ ^ p ≤
            ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p := by
        rw [norm_smul, Real.norm_eq_abs]
        refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
        exact mul_le_of_le_one_left (norm_nonneg _) h1_τ_abs
      have hterm2 :
          ‖(v x - vSeq m x) • mgradient (𝓡∂ (n + 1)) τ x‖ ^ p ≤
            V_τ.indicator (fun y ↦ C_τ ^ p * |vSeq m y - v y| ^ p) x := by
        by_cases hxV : x ∈ V_τ
        · rw [indicator_of_mem hxV, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_comm (C_τ ^ p)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hgτ_le x hxV) hp0.le)
            (Real.rpow_nonneg (abs_nonneg _) p)
        · have hx_supp : x ∉ tsupport τ := fun h ↦ hxV (hsupp_L h)
          rw [indicator_of_notMem hxV, mgradient_eq_zero_of_notMem_tsupport hx_supp,
            smul_zero, norm_zero, Real.zero_rpow hp0.ne']
      calc ‖(1 - τ x) • (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x) +
            (v x - vSeq m x) • mgradient (𝓡∂ (n + 1)) τ x‖ ^ p
          ≤ (‖(1 - τ x) • (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x)‖ +
              ‖(v x - vSeq m x) • mgradient (𝓡∂ (n + 1)) τ x‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le
        _ ≤ 2 ^ p * (‖(1 - τ x) • (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x)‖ ^ p +
              ‖(v x - vSeq m x) • mgradient (𝓡∂ (n + 1)) τ x‖ ^ p) :=
            add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le
        _ ≤ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
              V_τ.indicator (fun y ↦ C_τ ^ p * |vSeq m y - v y| ^ p) x) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    obtain ⟨hv_Vτ_int, hv_Vτ_conv, _⟩ := hv_V V_τ hVτ_o hVτ_c
    have hgψ_meas (m : ℕ) : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (gψ m x)) dV :=
      ((hψ_w1p0 m).hasWeakMGradientLoc).aestronglyMeasurable_globalBorelFrame hp0
    have hgψ_lp (m : ℕ) : MemLp (fun x ↦ ‖gψ m x‖) (ENNReal.ofReal p) dV :=
      (hψ_w1p0 m).memLp_norm_g
    have hgψ_diff_int (m : ℕ) : Integrable (fun x ↦ ‖gψ m x - r x‖ ^ p) dV := by
      have hF_gψm := memLp_globalBorelFrame (hgψ_meas m) (hgψ_lp m)
      have hF_diff : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gψ m x - r x))
          (ENNReal.ofReal p) dV :=
        (hF_gψm.sub hF_r).ae_eq (Eventually.of_forall fun x ↦ by simp [map_sub])
      exact integrable_norm_rpow_of_memLp hp0 (memLp_norm_of_memLp_globalBorelFrame hF_diff)
    have hgψ_tendsto : Tendsto (fun m ↦ ∫ x, ‖gψ m x - r x‖ ^ p ∂dV) atTop (𝓝 0) := by
      have hlim : Tendsto
          (fun m ↦ 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
            C_τ ^ p * ∫ x in V_τ, |vSeq m x - v x| ^ p ∂dV)) atTop (𝓝 0) := by
        simpa using (hv_tendsto.add (hv_Vτ_conv.const_mul (C_τ ^ p))).const_mul (2 ^ p)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun m ↦ ?_)
      have hint_ind : Integrable
          (V_τ.indicator (fun y ↦ C_τ ^ p * |vSeq m y - v y| ^ p)) dV :=
        (integrable_indicator_iff hVτ_o.measurableSet).mpr ((hv_Vτ_int m).const_mul (C_τ ^ p))
      calc ∫ x, ‖gψ m x - r x‖ ^ p ∂dV
          ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p +
              V_τ.indicator (fun y ↦ C_τ ^ p * |vSeq m y - v y| ^ p) x) ∂dV :=
            integral_mono (hgψ_diff_int m) (((hv_int m).add hint_ind).const_mul (2 ^ p))
              (hgψ_bound m)
        _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV) +
              C_τ ^ p * ∫ x in V_τ, |vSeq m x - v x| ^ p ∂dV) := by
            rw [integral_const_mul, integral_add (hv_int m) hint_ind,
              integral_indicator hVτ_o.measurableSet, integral_const_mul]
    have hgψ_norm_tendsto :
        Tendsto (fun m ↦ ∫ x, ‖gψ m x‖ ^ p ∂dV) atTop (𝓝 (∫ x, ‖r x‖ ^ p ∂dV)) :=
      tendsto_integral_norm_rpow_of_tendsto hp
        (hasBoundedDirichletIntegral_iff.mp hr_dir) hr_meas hgψ_lp hgψ_meas hgψ_tendsto
    have hcap_le_m (m : ℕ) :
        compactRelCapacity p (h - w) (gh - gw) K univ ≤
          ENNReal.ofReal (∫ x, ‖gψ m x‖ ^ p ∂dV) := by
      rw [compactRelCapacity_def]
      refine iInf₂_le_of_le (ψ m) (gψ m) (iInf₂_le_of_le (hψ_w1p0 m) (hψ_tr m) ?_)
      rw [Measure.restrict_univ]
    have hlim_ennreal :
        Tendsto (fun m ↦ ENNReal.ofReal (∫ x, ‖gψ m x‖ ^ p ∂dV)) atTop
          (𝓝 (ENNReal.ofReal (∫ x, ‖r x‖ ^ p ∂dV))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hgψ_norm_tendsto
    exact ge_of_tendsto' hlim_ennreal hcap_le_m
  refine ⟨w, gw, hw_neumann, ?_⟩
  have hcap_le :
      manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) ≤
        ENNReal.ofReal (∫ x, ‖r x‖ ^ p ∂dV) := by
    rw [manifoldRelCapacity_def, relCapacity_def]
    exact iSup₂_le fun K hK ↦ iSup_le fun hK_bd ↦ hcap_K K hK hK_bd
  exact hcap_le.trans_lt ENNReal.ofReal_lt_top

/-! ### 3. Theorem 2.1 (Necessity) (`\label{t2.1}`, `main.tex:426–924`) -/

/-- **Theorem 2.1 (Necessity)** (`\label{t2.1}`, `main.tex:426–924`): if Problem (1.1)–(1.3) has a
solution `(u, gu)` with bounded Dirichlet integral (`1 < p`, `(h, gh) ∈ W_{p, loc}^1(M)`), then
there exists `(w, gw) ∈ ℌ` (`MemNeumannHarmonicSpace p w gw`) such that
`manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤`. -/
theorem exists_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top_of_isDirichletPLaplaceSolution
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) {h u : M → ℝ}
    {gh gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hh : HasWeakMGradientLoc p h gh)
    (hu : IsDirichletPLaplaceSolution p h gh u gu) :
    ∃ (w : M → ℝ) (gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemNeumannHarmonicSpace p w gw ∧
      manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤ := by
  classical
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    rcases isDirichletPLaplaceSolution_iff.mp hu with ⟨hu_harm, hu_tr, hu_dir⟩
    have hu_loc : HasWeakMGradientLoc p u gu :=
      (isWeakPLaplaceHarmonicInterior_iff.mp hu_harm).1
    have hgu_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (gu x)) dV :=
      hu_loc.aestronglyMeasurable_globalBorelFrame hp0
    have hgu_lp : MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p) dV :=
      hasBoundedDirichletIntegral_iff.mp hu_dir
    have hgu_int : Integrable (fun x ↦ ‖gu x‖ ^ p) dV :=
      integrable_norm_rpow_of_memLp hp0 hgu_lp
    have hF_gu := memLp_globalBorelFrame hgu_meas hgu_lp
    obtain ⟨Ω, hΩ, _, _, hΩ_mono, hΩ_cov⟩ :=
      exists_exhaustion_isChartHalfBallUnion (n := n) x₀
    let SmoothCpt := {φ : M → ℝ // IsSmoothCompactSupport (n := n) φ}
    have : Nonempty SmoothCpt := ⟨⟨0, IsSmoothCompactSupport.zero⟩⟩
    let E (φ : M → ℝ) : ℝ :=
      ∫ x, ‖gu x - mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV
    let I : ℝ := ⨅ φ : SmoothCpt, E φ.1
    have hE_nn (φ : M → ℝ) : 0 ≤ E φ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hBdd : BddBelow (range (fun φ : SmoothCpt ↦ E φ.1)) :=
      ⟨0, by rintro _ ⟨φ, rfl⟩; exact hE_nn φ.1⟩
    have hI_le (φ : M → ℝ) (hφ : IsSmoothCompactSupport (n := n) φ) : I ≤ E φ :=
      ciInf_le hBdd ⟨φ, hφ⟩
    have hex_φ (i : ℕ) : ∃ φ : M → ℝ,
        IsSmoothCompactSupport (n := n) φ ∧ E φ < I + (1 / 2 : ℝ) ^ i := by
      have hlt : I < I + (1 / 2 : ℝ) ^ i := lt_add_of_pos_right I (by positivity)
      obtain ⟨φ, hφ_lt⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨φ.1, φ.2, hφ_lt⟩
    choose φ hφ hφ_lt using hex_φ
    have hE_int (ψ : M → ℝ) (hψ : IsSmoothCompactSupport (n := n) ψ) :
        Integrable (fun x ↦ ‖gu x - mgradient (𝓡∂ (n + 1)) ψ x‖ ^ p) dV := by
      have hF_ψ := memLp_globalBorelFrame
        (aestronglyMeasurable_mgradient_of_isSmoothCompactSupport hψ)
        (memLp_norm_mgradient_of_isSmoothCompactSupport p hψ)
      have hF_sub : MemLp
          (fun x ↦ globalBorelFrame (n := n) (M := M) x
            (gu x - mgradient (𝓡∂ (n + 1)) ψ x))
          (ENNReal.ofReal p) dV :=
        (hF_gu.sub hF_ψ).ae_eq (Eventually.of_forall fun _ ↦ by simp [map_sub])
      exact integrable_norm_rpow_of_memLp hp0 (memLp_norm_of_memLp_globalBorelFrame hF_sub)
    have hφ_grad_bdd (i : ℕ) :
        ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p ∂dV ≤
          2 ^ p * ((∫ x, ‖gu x‖ ^ p ∂dV) + I + 1) := by
      have hpt (x : M) :
          ‖mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p ≤
            2 ^ p * (‖gu x‖ ^ p + ‖gu x - mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p) := by
        have heq : mgradient (𝓡∂ (n + 1)) (φ i) x =
            gu x + -(gu x - mgradient (𝓡∂ (n + 1)) (φ i) x) := by abel
        have htri : ‖mgradient (𝓡∂ (n + 1)) (φ i) x‖ ≤
            ‖gu x‖ + ‖gu x - mgradient (𝓡∂ (n + 1)) (φ i) x‖ := by
          nth_rw 1 [heq]
          simpa only [norm_neg] using norm_add_le (gu x)
            (-(gu x - mgradient (𝓡∂ (n + 1)) (φ i) x))
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
      have hint_φ : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p) dV :=
        integrable_norm_rpow_of_memLp hp0
          (memLp_norm_mgradient_of_isSmoothCompactSupport p (hφ i))
      have hint_sub := hE_int (φ i) (hφ i)
      have hpow_le : (1 / 2 : ℝ) ^ i ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p ∂dV
          ≤ ∫ x, 2 ^ p * (‖gu x‖ ^ p + ‖gu x - mgradient (𝓡∂ (n + 1)) (φ i) x‖ ^ p) ∂dV :=
            integral_mono hint_φ ((hgu_int.add hint_sub).const_mul (2 ^ p)) hpt
        _ = 2 ^ p * ((∫ x, ‖gu x‖ ^ p ∂dV) + E (φ i)) := by
            rw [integral_const_mul, integral_add hgu_int hint_sub]
        _ ≤ 2 ^ p * ((∫ x, ‖gu x‖ ^ p ∂dV) + I + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hφ_lt i]) (by positivity)
    obtain ⟨r, rSeq, grSeq, hr_dir, hr_meas, hcomb, hr_int_gr, hr_tendsto_gr⟩ :=
      exists_mazur_convex_combination_gradient_tendsto hp
        (uSeq := φ) (gSeq := fun i ↦ mgradient (𝓡∂ (n + 1)) (φ i))
        (fun i ↦ aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hφ i))
        (fun i ↦ memLp_norm_mgradient_of_isSmoothCompactSupport p (hφ i))
        hφ_grad_bdd
    have hrSeq_prop (m : ℕ) :
        IsSmoothCompactSupport (n := n) (rSeq m) ∧
        grSeq m = mgradient (𝓡∂ (n + 1)) (rSeq m) ∧
        E (rSeq m) ≤ I + (1 / 2 : ℝ) ^ m := by
      rcases hcomb m with ⟨S, w, hSne, hSge, hwnn, hwsum, hr_eq, hgr_eq⟩
      have hr_cpt : IsSmoothCompactSupport (n := n) (rSeq m) := by
        rw [hr_eq]
        exact IsSmoothCompactSupport.finset_sum_smul S w φ fun i _ ↦ hφ i
      have hgr : grSeq m = mgradient (𝓡∂ (n + 1)) (rSeq m) := by
        rw [hr_eq, hgr_eq, mgradient_finset_sum_smul S w φ
          fun i _ ↦ (isSmoothCompactSupport_iff.mp (hφ i)).1.of_le (by decide)]
      have hconv_le : E (rSeq m) ≤ ∑ i ∈ S, w i * E (φ i) := by
        dsimp only [E]
        rw [← hgr, hgr_eq]
        exact (convex_comb_dirichlet_sub_le hp.le S w hwnn hwsum gu
          (fun i ↦ mgradient (𝓡∂ (n + 1)) (φ i))
          (fun i _ ↦ (hgu_meas.sub
            (aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hφ i))).congr
            (Eventually.of_forall fun _ ↦ (map_sub _ _ _).symm))
          (fun i _ ↦ hE_int (φ i) (hφ i))).2
      have hsum_le : ∑ i ∈ S, w i * E (φ i) ≤ I + (1 / 2 : ℝ) ^ m := by
        calc ∑ i ∈ S, w i * E (φ i)
            ≤ ∑ i ∈ S, w i * (I + (1 / 2 : ℝ) ^ m) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hwnn i hi)
              have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ m :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (hSge i hi)
              linarith [hφ_lt i]
          _ = (∑ i ∈ S, w i) * (I + (1 / 2 : ℝ) ^ m) := (Finset.sum_mul S w _).symm
          _ = I + (1 / 2 : ℝ) ^ m := by rw [hwsum, one_mul]
      exact ⟨hr_cpt, hgr, hconv_le.trans hsum_le⟩
    have hrSeq_cpt (m : ℕ) : IsSmoothCompactSupport (n := n) (rSeq m) := (hrSeq_prop m).1
    have hgrSeq_eq (m : ℕ) : grSeq m = mgradient (𝓡∂ (n + 1)) (rSeq m) := (hrSeq_prop m).2.1
    have hr_int (m : ℕ) :
        Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p) dV := by
      simpa only [← hgrSeq_eq m] using hr_int_gr m
    have hr_tendsto :
        Tendsto (fun m ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV)
          atTop (𝓝 0) := by
      simpa only [← hgrSeq_eq] using hr_tendsto_gr
    have hgeom : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)
    have hEr_tendsto_I : Tendsto (fun m ↦ E (rSeq m)) atTop (𝓝 I) := by
      have hupper : Tendsto (fun m : ℕ ↦ I + (1 / 2 : ℝ) ^ m) atTop (𝓝 I) := by
        simpa using tendsto_const_nhds.add hgeom
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun m ↦ hI_le (rSeq m) (hrSeq_cpt m)) (fun m ↦ (hrSeq_prop m).2.2)
    have hr_lp : MemLp (fun x ↦ ‖r x‖) (ENNReal.ofReal p) dV :=
      hasBoundedDirichletIntegral_iff.mp hr_dir
    have hEr_tendsto_r :
        Tendsto (fun m ↦ E (rSeq m)) atTop (𝓝 (∫ x, ‖(gu - r) x‖ ^ p ∂dV)) :=
      tendsto_integral_norm_sub_rpow_of_tendsto hp hgu_lp hgu_meas hr_lp hr_meas
        (fun m ↦ memLp_norm_mgradient_of_isSmoothCompactSupport p (hrSeq_cpt m))
        (fun m ↦ aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hrSeq_cpt m))
        hr_tendsto
    have hI_eq : ∫ x, ‖(gu - r) x‖ ^ p ∂dV = I :=
      tendsto_nhds_unique hEr_tendsto_r hEr_tendsto_I
    have hmin : ∀ ψ : M → ℝ, IsSmoothCompactSupport (n := n) ψ → ∀ t : ℝ,
        ∫ x, ‖(gu - r) x‖ ^ p ∂dV ≤
          ∫ x, ‖(gu - r) x + t • mgradient (𝓡∂ (n + 1)) ψ x‖ ^ p ∂dV := by
      intro ψ hψ t
      rw [hI_eq]
      let g₀ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
        fun x ↦ gu x + t • mgradient (𝓡∂ (n + 1)) ψ x
      have hF_ψ := memLp_globalBorelFrame
        (aestronglyMeasurable_mgradient_of_isSmoothCompactSupport hψ)
        (memLp_norm_mgradient_of_isSmoothCompactSupport p hψ)
      have hg₀_meas : AEStronglyMeasurable
          (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₀ x)) dV := by
        have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₀ x)) =
            fun x ↦ globalBorelFrame (n := n) (M := M) x (gu x) +
              t • globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) ψ x) := by
          ext x; simp [g₀, map_add, map_smul]
        rw [heq]
        exact hgu_meas.add
          ((aestronglyMeasurable_mgradient_of_isSmoothCompactSupport hψ).const_smul t)
      have hF_g₀ : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₀ x))
          (ENNReal.ofReal p) dV :=
        (hF_gu.add (hF_ψ.const_smul t)).ae_eq
          (Eventually.of_forall fun _ ↦ by simp [g₀, map_add, map_smul])
      have hg₀_lp : MemLp (fun x ↦ ‖g₀ x‖) (ENNReal.ofReal p) dV :=
        memLp_norm_of_memLp_globalBorelFrame hF_g₀
      have hlim := tendsto_integral_norm_sub_rpow_of_tendsto hp hg₀_lp hg₀_meas hr_lp hr_meas
        (fun m ↦ memLp_norm_mgradient_of_isSmoothCompactSupport p (hrSeq_cpt m))
        (fun m ↦ aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hrSeq_cpt m))
        hr_tendsto
      have hle_m (m : ℕ) : I ≤ ∫ x, ‖g₀ x - mgradient (𝓡∂ (n + 1)) (rSeq m) x‖ ^ p ∂dV := by
        have hsub_cpt : IsSmoothCompactSupport (n := n) (rSeq m - t • ψ) :=
          (hrSeq_cpt m).sub (hψ.smul t)
        have h1 := hI_le (rSeq m - t • ψ) hsub_cpt
        have hrm_sm := (isSmoothCompactSupport_iff.mp (hrSeq_cpt m)).1
        have hψ_sm := (isSmoothCompactSupport_iff.mp (hψ.smul t)).1
        have hgrad : mgradient (𝓡∂ (n + 1)) (rSeq m - t • ψ) =
            mgradient (𝓡∂ (n + 1)) (rSeq m) - t • mgradient (𝓡∂ (n + 1)) ψ := by
          rw [mgradient_sub_of_contMDiff hrm_sm hψ_sm, mgradient_smul]
        refine h1.trans_eq ?_
        dsimp only [E, g₀]
        rw [hgrad]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.sub_apply, Pi.smul_apply]
        have hid : gu x - (mgradient (𝓡∂ (n + 1)) (rSeq m) x -
              t • mgradient (𝓡∂ (n + 1)) ψ x) =
            gu x + t • mgradient (𝓡∂ (n + 1)) ψ x -
              mgradient (𝓡∂ (n + 1)) (rSeq m) x := by abel
        rw [hid]
      have hgoal_eq :
          ∫ x, ‖g₀ x - r x‖ ^ p ∂dV =
            ∫ x, ‖(gu - r) x + t • mgradient (𝓡∂ (n + 1)) ψ x‖ ^ p ∂dV := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [g₀, Pi.sub_apply]
        have hid : gu x + t • mgradient (𝓡∂ (n + 1)) ψ x - r x =
            (gu x - r x) + t • mgradient (𝓡∂ (n + 1)) ψ x := by abel
        rw [hid]
      rw [← hgoal_eq]
      exact ge_of_tendsto' hlim hle_m
    set Ω₀ := Ω 0
    have hΩ₀ : IsChartHalfBallUnion (n := n) Ω₀ := hΩ 0
    let α (m : ℕ) : ℝ := (1 / dV.real Ω₀) * ∫ x in Ω₀, rSeq m x ∂dV
    obtain ⟨C_P, hC_P, hpoinc_Ω₀⟩ := exists_poincare_mean_le_of_isChartHalfBallUnion hp.le hΩ₀
    have hrSeq_on_Ω₀ (m : ℕ) :
        HasWeakMGradientOn p Ω₀ (rSeq m) (mgradient (𝓡∂ (n + 1)) (rSeq m)) :=
      HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp0 hΩ₀.isCompact_closure
        (isSmoothCompactSupport_iff.mp (hrSeq_cpt m)).1
    have hpoinc_single (m : ℕ) :
        ∫ x in Ω₀, |rSeq m x - α m| ^ p ∂dV ≤
          C_P * ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x‖ ^ p ∂dV := by
      have h1 := hpoinc_Ω₀ (rSeq m) (mgradient (𝓡∂ (n + 1)) (rSeq m)) (hrSeq_on_Ω₀ m)
      have hint_m : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x‖ ^ p) dV :=
        integrable_norm_rpow_of_memLp hp0
          (memLp_norm_mgradient_of_isSmoothCompactSupport p (hrSeq_cpt m))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hint_m
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) hC_P.le)
    have hpoinc_pair (m l : ℕ) :
        ∫ x in Ω₀, |(rSeq m x - rSeq l x) - (α m - α l)| ^ p ∂dV ≤
          C_P * (2 ^ p *
            ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
              ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p ∂dV)) := by
      have hsub_on : HasWeakMGradientOn p Ω₀ (rSeq m - rSeq l)
          (mgradient (𝓡∂ (n + 1)) (rSeq m) - mgradient (𝓡∂ (n + 1)) (rSeq l)) :=
        (hrSeq_on_Ω₀ m).sub hp0 (hrSeq_on_Ω₀ l)
      have h1 := hpoinc_Ω₀ (rSeq m - rSeq l)
        (mgradient (𝓡∂ (n + 1)) (rSeq m) - mgradient (𝓡∂ (n + 1)) (rSeq l)) hsub_on
      have : IsFiniteMeasure (dV.restrict Ω₀) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hΩ₀.measure_lt_top⟩
      have hint_rm : IntegrableOn (rSeq m) Ω₀ dV :=
        (hrSeq_on_Ω₀ m).memLp_u.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
      have hint_rl : IntegrableOn (rSeq l) Ω₀ dV :=
        (hrSeq_on_Ω₀ l).memLp_u.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
      have hmean_sub :
          (1 / dV.real Ω₀) * (∫ x in Ω₀, (rSeq m - rSeq l) x ∂dV) = α m - α l := by
        dsimp only [Pi.sub_apply, α]
        rw [integral_sub hint_rm hint_rl, mul_sub]
      dsimp only at h1
      rw [hmean_sub] at h1
      have hpt (x : M) :
          ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - mgradient (𝓡∂ (n + 1)) (rSeq l) x‖ ^ p ≤
            2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
              ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p) := by
        have heq : mgradient (𝓡∂ (n + 1)) (rSeq m) x - mgradient (𝓡∂ (n + 1)) (rSeq l) x =
            (mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x) +
              -(mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x) := by abel
        have htri :
            ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - mgradient (𝓡∂ (n + 1)) (rSeq l) x‖ ≤
              ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ +
                ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ := by
          rw [heq]; simpa only [norm_neg] using norm_add_le
            (mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x)
            (-(mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x))
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
      have hint_diff : IntegrableOn
          (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x -
            mgradient (𝓡∂ (n + 1)) (rSeq l) x‖ ^ p) Ω₀ dV :=
        hsub_on.integrableOn_norm_rpow hp0
      have hdom : Integrable
          (fun x ↦ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
            ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p)) dV :=
        ((hr_int m).add (hr_int l)).const_mul (2 ^ p)
      have hgrad_le :
          ∫ x in Ω₀, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x -
              mgradient (𝓡∂ (n + 1)) (rSeq l) x‖ ^ p ∂dV ≤
            2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
              ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p ∂dV) := by
        calc ∫ x in Ω₀, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x -
                mgradient (𝓡∂ (n + 1)) (rSeq l) x‖ ^ p ∂dV
            ≤ ∫ x in Ω₀, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p) ∂dV :=
              integral_mono hint_diff hdom.integrableOn hpt
          _ ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p) ∂dV :=
              setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ by positivity)
          _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
                ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p ∂dV) := by
              rw [integral_const_mul, integral_add (hr_int m) (hr_int l)]
      exact h1.trans (mul_le_mul_of_nonneg_left hgrad_le hC_P.le)
    by_cases hα_unbdd : Tendsto (fun m ↦ |α m|) atTop atTop
    · -- Case 2 (`main.tex:646–924`): `|α_m| → ∞`
      have hgrad_rSeq_tendsto :
          Tendsto (fun s ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq s) x‖ ^ p ∂dV)
            atTop (𝓝 (∫ x, ‖r x‖ ^ p ∂dV)) :=
        tendsto_integral_norm_rpow_of_tendsto hp hr_lp hr_meas
          (fun s ↦ memLp_norm_mgradient_of_isSmoothCompactSupport p (hrSeq_cpt s))
          (fun s ↦ aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hrSeq_cpt s))
          hr_tendsto
      have hex_s (m : ℕ) : ∃ s ≥ m,
          α s ≠ 0 ∧
          (∫ x in Ω₀, |α m - (α m / α s) * rSeq s x| ^ p ∂dV) < (1 / 2 : ℝ) ^ m ∧
          |α m / α s| < (1 / 2 : ℝ) ^ m := by
        have hrat_zero : Tendsto (fun s ↦ |α m / α s|) atTop (𝓝 0) := by
          have h1 : Tendsto (fun s ↦ |α m| * (|α s|)⁻¹) atTop (𝓝 0) := by
            simpa using hα_unbdd.inv_tendsto_atTop.const_mul |α m|
          refine h1.congr fun s ↦ ?_
          rw [abs_div, div_eq_mul_inv]
        have hprod_zero :
            Tendsto (fun s ↦ |α m / α s| ^ p *
              (C_P * ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq s) x‖ ^ p ∂dV)) atTop (𝓝 0) := by
          have hpow0 : Tendsto (fun s ↦ |α m / α s| ^ p) atTop (𝓝 0) := by
            simpa [Real.zero_rpow hp0.ne'] using hrat_zero.rpow_const (Or.inr hp0.le)
          simpa using hpow0.mul (hgrad_rSeq_tendsto.const_mul C_P)
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        have hev : ∀ᶠ s in atTop,
            m ≤ s ∧ (1 : ℝ) ≤ |α s| ∧
            |α m / α s| ^ p *
              (C_P * ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq s) x‖ ^ p ∂dV) < (1 / 2 : ℝ) ^ m ∧
            |α m / α s| < (1 / 2 : ℝ) ^ m :=
          (eventually_ge_atTop m).and <|
            (hα_unbdd.eventually_ge_atTop 1).and <|
              (hprod_zero.eventually (gt_mem_nhds hpos)).and
                (hrat_zero.eventually (gt_mem_nhds hpos))
        obtain ⟨s, hms, hαs_ge, hprod_lt, hrat_lt⟩ := hev.exists
        have hαs_ne : α s ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hαs_ge; linarith
        refine ⟨s, hms, hαs_ne, ?_, hrat_lt⟩
        have hid (x : M) :
            |α m - (α m / α s) * rSeq s x| ^ p =
              |α m / α s| ^ p * |rSeq s x - α s| ^ p := by
          have hsub : α m - (α m / α s) * rSeq s x = -(α m / α s) * (rSeq s x - α s) := by
            field_simp [hαs_ne]; ring
          rw [hsub, abs_mul, abs_neg, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        simp_rw [hid, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hpoinc_single s)
          (Real.rpow_nonneg (abs_nonneg _) p)).trans_lt hprod_lt
      choose s hs_ge hs_ne hs_int_lt hs_rat_lt using hex_s
      let vSeq (m : ℕ) : M → ℝ := rSeq m - (α m / α (s m)) • rSeq (s m)
      have hvSeq_cpt (m : ℕ) : IsSmoothCompactSupport (n := n) (vSeq m) :=
        (hrSeq_cpt m).sub ((hrSeq_cpt (s m)).smul (α m / α (s m)))
      have hgvSeq_eq (m : ℕ) :
          mgradient (𝓡∂ (n + 1)) (vSeq m) =
            mgradient (𝓡∂ (n + 1)) (rSeq m) -
              (α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) := by
        dsimp only [vSeq]
        rw [mgradient_sub_of_contMDiff
          (isSmoothCompactSupport_iff.mp (hrSeq_cpt m)).1
          (isSmoothCompactSupport_iff.mp ((hrSeq_cpt (s m)).smul _)).1,
          mgradient_smul]
      have hv_int (m : ℕ) :
          Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p) dV := by
        have hF_v := memLp_globalBorelFrame
          (aestronglyMeasurable_mgradient_of_isSmoothCompactSupport (hvSeq_cpt m))
          (memLp_norm_mgradient_of_isSmoothCompactSupport p (hvSeq_cpt m))
        have hF_r := memLp_globalBorelFrame hr_meas hr_lp
        have hF_diff : MemLp
            (fun x ↦ globalBorelFrame (n := n) (M := M) x
              (mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x))
            (ENNReal.ofReal p) dV :=
          (hF_v.sub hF_r).ae_eq (Eventually.of_forall fun _ ↦ by simp [map_sub])
        exact integrable_norm_rpow_of_memLp hp0 (memLp_norm_of_memLp_globalBorelFrame hF_diff)
      have hv_tendsto :
          Tendsto (fun m ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV)
            atTop (𝓝 0) := by
        have hs_atTop : Tendsto s atTop atTop := tendsto_atTop_mono hs_ge tendsto_id
        have hgrad_sm :
            Tendsto (fun m ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p ∂dV)
              atTop (𝓝 (∫ x, ‖r x‖ ^ p ∂dV)) :=
          hgrad_rSeq_tendsto.comp hs_atTop
        have hpow_geom : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) ^ p) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hp0.ne'] using hgeom.rpow_const (Or.inr hp0.le)
        have hlim : Tendsto
            (fun m ↦ 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
              ((1 / 2 : ℝ) ^ m) ^ p *
                ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p ∂dV))
            atTop (𝓝 0) := by
          simpa using (hr_tendsto.add (hpow_geom.mul hgrad_sm)).const_mul (2 ^ p)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun m ↦ ?_)
        have hpt (x : M) :
            ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ≤
              2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                ((1 / 2 : ℝ) ^ m) ^ p * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p) := by
          rw [hgvSeq_eq m]
          dsimp only [Pi.sub_apply, Pi.smul_apply]
          have heq : mgradient (𝓡∂ (n + 1)) (rSeq m) x -
                (α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x - r x =
              (mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x) +
                -((α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x) := by abel
          have htri :
              ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x -
                  (α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x - r x‖ ≤
                ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ +
                  |α m / α (s m)| * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ := by
            rw [heq]
            simpa only [norm_neg, norm_smul, Real.norm_eq_abs] using norm_add_le
              (mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x)
              (-((α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x))
          calc ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x -
                (α m / α (s m)) • mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x - r x‖ ^ p
              ≤ (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ +
                  |α m / α (s m)| * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
            _ ≤ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                  (|α m / α (s m)| * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖) ^ p) :=
                add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (by positivity) hp0.le
            _ ≤ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                  ((1 / 2 : ℝ) ^ m) ^ p * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p) := by
                rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
                refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (abs_nonneg _) (hs_rat_lt m).le hp0.le)
                    (Real.rpow_nonneg (norm_nonneg _) p))) (by positivity)
        have hint_sm : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p) dV :=
          integrable_norm_rpow_of_memLp hp0
            (memLp_norm_mgradient_of_isSmoothCompactSupport p (hrSeq_cpt (s m)))
        have hdom : Integrable
            (fun x ↦ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
              ((1 / 2 : ℝ) ^ m) ^ p * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p)) dV :=
          ((hr_int m).add (hint_sm.const_mul (((1 / 2 : ℝ) ^ m) ^ p))).const_mul (2 ^ p)
        calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq m) x - r x‖ ^ p ∂dV
            ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p +
                ((1 / 2 : ℝ) ^ m) ^ p * ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p) ∂dV :=
              integral_mono (hv_int m) hdom hpt
          _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
                ((1 / 2 : ℝ) ^ m) ^ p *
                  ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq (s m)) x‖ ^ p ∂dV) := by
              rw [integral_const_mul,
                integral_add (hr_int m) (hint_sm.const_mul (((1 / 2 : ℝ) ^ m) ^ p)),
                integral_const_mul]
      have hcauchy₀ : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
          ∫ x in Ω₀, |vSeq m x - vSeq l x| ^ p ∂dV < ε := by
        intro ε hε
        let δ₁ : ℝ := ε / (4 * C_P * 2 ^ p * 2 ^ p)
        let δ₂ : ℝ := ε / (4 * 2 ^ p * 2 ^ p)
        have hδ₁ : 0 < δ₁ := by positivity
        have hδ₂ : 0 < δ₂ := by positivity
        obtain ⟨N₁, hN₁⟩ := (hr_tendsto.eventually (gt_mem_nhds hδ₁)).exists_forall_of_atTop
        obtain ⟨N₂, hN₂⟩ := (hgeom.eventually (gt_mem_nhds hδ₂)).exists_forall_of_atTop
        refine ⟨max N₁ N₂, fun m hm l hl ↦ ?_⟩
        have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
        have hl₁ : N₁ ≤ l := (le_max_left _ _).trans hl
        have hm₂ : N₂ ≤ m := (le_max_right _ _).trans hm
        have hl₂ : N₂ ≤ l := (le_max_right _ _).trans hl
        have hpt (x : M) :
            |vSeq m x - vSeq l x| ^ p ≤
              2 ^ p * (|(rSeq m x - rSeq l x) - (α m - α l)| ^ p +
                2 ^ p * (|α m - (α m / α (s m)) * rSeq (s m) x| ^ p +
                  |α l - (α l / α (s l)) * rSeq (s l) x| ^ p)) := by
          dsimp only [vSeq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hid : (rSeq m x - α m / α (s m) * rSeq (s m) x) -
                (rSeq l x - α l / α (s l) * rSeq (s l) x) =
              ((rSeq m x - rSeq l x) - (α m - α l)) +
                ((α m - α m / α (s m) * rSeq (s m) x) +
                  -(α l - α l / α (s l) * rSeq (s l) x)) := by ring
          have htri1 :
              |(rSeq m x - α m / α (s m) * rSeq (s m) x) -
                  (rSeq l x - α l / α (s l) * rSeq (s l) x)| ≤
                |(rSeq m x - rSeq l x) - (α m - α l)| +
                  |(α m - α m / α (s m) * rSeq (s m) x) +
                    -(α l - α l / α (s l) * rSeq (s l) x)| := by
            rw [hid]; exact abs_add_le _ _
          have htri2 :
              |(α m - α m / α (s m) * rSeq (s m) x) +
                  -(α l - α l / α (s l) * rSeq (s l) x)| ≤
                |α m - α m / α (s m) * rSeq (s m) x| +
                  |α l - α l / α (s l) * rSeq (s l) x| := by
            simpa only [abs_neg] using abs_add_le
              (α m - α m / α (s m) * rSeq (s m) x)
              (-(α l - α l / α (s l) * rSeq (s l) x))
          have hstep2 :
              |(α m - α m / α (s m) * rSeq (s m) x) +
                  -(α l - α l / α (s l) * rSeq (s l) x)| ^ p ≤
                2 ^ p * (|α m - α m / α (s m) * rSeq (s m) x| ^ p +
                  |α l - α l / α (s l) * rSeq (s l) x| ^ p) :=
            (Real.rpow_le_rpow (abs_nonneg _) htri2 hp0.le).trans
              (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
          exact (Real.rpow_le_rpow (abs_nonneg _) htri1 hp0.le).trans
            ((add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le).trans
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl hstep2) (by positivity)))
        have hcont_int {f : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f) :
            IntegrableOn (fun x ↦ |f x| ^ p) Ω₀ dV :=
          (HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp0
            hΩ₀.isCompact_closure hf).integrableOn_rpow hp0
        have hrm_s := (isSmoothCompactSupport_iff.mp (hrSeq_cpt m)).1
        have hrl_s := (isSmoothCompactSupport_iff.mp (hrSeq_cpt l)).1
        have hrsm_s := (isSmoothCompactSupport_iff.mp (hrSeq_cpt (s m))).1
        have hrsl_s := (isSmoothCompactSupport_iff.mp (hrSeq_cpt (s l))).1
        have hint_vdiff : IntegrableOn (fun x ↦ |vSeq m x - vSeq l x| ^ p) Ω₀ dV :=
          hcont_int ((hrm_s.sub (contMDiff_const.mul hrsm_s)).sub
            (hrl_s.sub (contMDiff_const.mul hrsl_s)))
        have hint_p1 : IntegrableOn
            (fun x ↦ |(rSeq m x - rSeq l x) - (α m - α l)| ^ p) Ω₀ dV :=
          hcont_int ((hrm_s.sub hrl_s).sub contMDiff_const)
        have hint_p2 : IntegrableOn
            (fun x ↦ |α m - (α m / α (s m)) * rSeq (s m) x| ^ p) Ω₀ dV :=
          hcont_int (contMDiff_const.sub (contMDiff_const.mul hrsm_s))
        have hint_p3 : IntegrableOn
            (fun x ↦ |α l - (α l / α (s l)) * rSeq (s l) x| ^ p) Ω₀ dV :=
          hcont_int (contMDiff_const.sub (contMDiff_const.mul hrsl_s))
        have hint_p23 : IntegrableOn
            (fun x ↦ 2 ^ p * (|α m - (α m / α (s m)) * rSeq (s m) x| ^ p +
              |α l - (α l / α (s l)) * rSeq (s l) x| ^ p)) Ω₀ dV :=
          (hint_p2.add hint_p3).const_mul (2 ^ p)
        calc ∫ x in Ω₀, |vSeq m x - vSeq l x| ^ p ∂dV
            ≤ ∫ x in Ω₀, 2 ^ p * (|(rSeq m x - rSeq l x) - (α m - α l)| ^ p +
                2 ^ p * (|α m - (α m / α (s m)) * rSeq (s m) x| ^ p +
                  |α l - (α l / α (s l)) * rSeq (s l) x| ^ p)) ∂dV :=
              integral_mono hint_vdiff ((hint_p1.add hint_p23).const_mul (2 ^ p)) hpt
          _ = 2 ^ p * ((∫ x in Ω₀, |(rSeq m x - rSeq l x) - (α m - α l)| ^ p ∂dV) +
                2 ^ p * ((∫ x in Ω₀, |α m - (α m / α (s m)) * rSeq (s m) x| ^ p ∂dV) +
                  ∫ x in Ω₀, |α l - (α l / α (s l)) * rSeq (s l) x| ^ p ∂dV)) := by
              rw [integral_const_mul, integral_add hint_p1 hint_p23,
                integral_const_mul, integral_add hint_p2 hint_p3]
          _ ≤ 2 ^ p * (C_P * (2 ^ p *
                ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq m) x - r x‖ ^ p ∂dV) +
                  ∫ x, ‖mgradient (𝓡∂ (n + 1)) (rSeq l) x - r x‖ ^ p ∂dV)) +
                2 ^ p * ((1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ l)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (hpoinc_pair m l)
                  (mul_le_mul_of_nonneg_left
                    (add_le_add (hs_int_lt m).le (hs_int_lt l).le) (by positivity)))
                (by positivity)
          _ < 2 ^ p * (C_P * (2 ^ p * (δ₁ + δ₁)) + 2 ^ p * (δ₂ + δ₂)) := by
              refine mul_lt_mul_of_pos_left (add_lt_add ?_ ?_) (by positivity)
              · exact mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_left (add_lt_add (hN₁ m hm₁) (hN₁ l hl₁)) (by positivity))
                  hC_P
              · exact mul_lt_mul_of_pos_left (add_lt_add (hN₂ m hm₂) (hN₂ l hl₂)) (by positivity)
          _ = ε := by
              have hCne : C_P ≠ 0 := hC_P.ne'
              have h2ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
              dsimp only [δ₁, δ₂]
              field_simp [hCne, h2ne]
              ring
      exact exists_neumann_and_capacity_of_cauchy_on_omega hp hh hu_loc hu_tr hu_dir
        hΩ hΩ_mono hΩ_cov hr_dir hr_meas hmin hvSeq_cpt hv_int hv_tendsto hcauchy₀
    · -- Case 1 (`main.tex:518–644`): `α_m` has a bounded subsequence
      rw [Filter.tendsto_atTop_atTop] at hα_unbdd
      push Not at hα_unbdd
      rcases hα_unbdd with ⟨B₀, hB₀⟩
      let B : ℝ := max B₀ 0
      have hfreq (N : ℕ) : ∃ m ≥ N, α m ∈ Icc (-B) B := by
        obtain ⟨m, hmN, hmlt⟩ := hB₀ N
        have habs : |α m| ≤ B := hmlt.le.trans (le_max_left B₀ 0)
        exact ⟨m, hmN, abs_le.mp habs⟩
      choose next hnext_ge hnext_mem using hfreq
      let sub₁ : ℕ → ℕ := fun k ↦ Nat.recOn k (next 0) fun _ prev ↦ next (prev + 1)
      have hsub₁_mono : StrictMono sub₁ :=
        strictMono_nat_of_lt_succ fun k ↦ hnext_ge (sub₁ k + 1)
      have hsub₁_mem (k : ℕ) : α (sub₁ k) ∈ Icc (-B) B := by
        cases k with
        | zero => exact hnext_mem 0
        | succ k => exact hnext_mem (sub₁ k + 1)
      obtain ⟨α_star, _, sub₂, hsub₂_mono, hα_conv⟩ :=
        isCompact_Icc.isSeqCompact hsub₁_mem
      let sub : ℕ → ℕ := sub₁ ∘ sub₂
      have hsub_mono : StrictMono sub := hsub₁_mono.comp hsub₂_mono
      let vSeq (j : ℕ) : M → ℝ := rSeq (sub j)
      have hvSeq_cpt (j : ℕ) : IsSmoothCompactSupport (n := n) (vSeq j) :=
        hrSeq_cpt (sub j)
      have hv_int (j : ℕ) :
          Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq j) x - r x‖ ^ p) dV :=
        hr_int (sub j)
      have hv_tendsto :
          Tendsto (fun j ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq j) x - r x‖ ^ p ∂dV)
            atTop (𝓝 0) :=
        hr_tendsto.comp hsub_mono.tendsto_atTop
      have hcauchy₀ : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ l ≥ N,
          ∫ x in Ω₀, |vSeq j x - vSeq l x| ^ p ∂dV < ε := by
        intro ε hε
        have hΩ₀_rpos : 0 < dV.real Ω₀ :=
          ENNReal.toReal_pos hΩ₀.measure_ne_zero hΩ₀.measure_lt_top.ne
        let δ₁ : ℝ := ε / (4 * C_P * 2 ^ p * 2 ^ p)
        let δ₂ : ℝ := (ε / (2 * 2 ^ p * dV.real Ω₀)) ^ (1 / p) / 2
        have hδ₁ : 0 < δ₁ := by positivity
        have hδ₂ : 0 < δ₂ := by positivity
        obtain ⟨N₁, hN₁⟩ := (hv_tendsto.eventually (gt_mem_nhds hδ₁)).exists_forall_of_atTop
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hα_conv δ₂ hδ₂
        refine ⟨max N₁ N₂, fun j hj l hl ↦ ?_⟩
        have hj₁ : N₁ ≤ j := (le_max_left _ _).trans hj
        have hl₁ : N₁ ≤ l := (le_max_left _ _).trans hl
        have hj₂ : N₂ ≤ j := (le_max_right _ _).trans hj
        have hl₂ : N₂ ≤ l := (le_max_right _ _).trans hl
        have hα_diff : |α (sub j) - α (sub l)| < 2 * δ₂ := by
          have h1 := hN₂ j hj₂
          have h2 := hN₂ l hl₂
          rw [Real.dist_eq] at h1 h2
          calc |α (sub j) - α (sub l)|
              = |(α (sub j) - α_star) - (α (sub l) - α_star)| := by ring_nf
            _ ≤ |α (sub j) - α_star| + |α (sub l) - α_star| := abs_sub _ _
            _ < δ₂ + δ₂ := add_lt_add h1 h2
            _ = 2 * δ₂ := by ring
        have hα_pow : |α (sub j) - α (sub l)| ^ p < ε / (2 * 2 ^ p * dV.real Ω₀) := by
          have h2δ₂ : 2 * δ₂ = (ε / (2 * 2 ^ p * dV.real Ω₀)) ^ (1 / p) := by
            dsimp only [δ₂]; ring
          have hlt := Real.rpow_lt_rpow (abs_nonneg _) hα_diff hp0
          rw [h2δ₂, one_div, Real.rpow_inv_rpow (by positivity) hp0.ne'] at hlt
          exact hlt
        have hpt (x : M) :
            |vSeq j x - vSeq l x| ^ p ≤
              2 ^ p * (|(vSeq j x - vSeq l x) - (α (sub j) - α (sub l))| ^ p +
                |α (sub j) - α (sub l)| ^ p) := by
          have hid : vSeq j x - vSeq l x =
              ((vSeq j x - vSeq l x) - (α (sub j) - α (sub l))) +
                (α (sub j) - α (sub l)) := by ring
          have htri : |vSeq j x - vSeq l x| ≤
              |(vSeq j x - vSeq l x) - (α (sub j) - α (sub l))| +
                |α (sub j) - α (sub l)| := by
            nth_rw 1 [hid]; exact abs_add_le _ _
          exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
            (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
        have hcont_int {f : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f) :
            IntegrableOn (fun x ↦ |f x| ^ p) Ω₀ dV :=
          (HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp0
            hΩ₀.isCompact_closure hf).integrableOn_rpow hp0
        have hrj_s := (isSmoothCompactSupport_iff.mp (hvSeq_cpt j)).1
        have hrl_s := (isSmoothCompactSupport_iff.mp (hvSeq_cpt l)).1
        have hint_vdiff : IntegrableOn (fun x ↦ |vSeq j x - vSeq l x| ^ p) Ω₀ dV :=
          hcont_int (hrj_s.sub hrl_s)
        have hint_p1 : IntegrableOn
            (fun x ↦ |(vSeq j x - vSeq l x) - (α (sub j) - α (sub l))| ^ p) Ω₀ dV :=
          hcont_int ((hrj_s.sub hrl_s).sub contMDiff_const)
        have hint_const : IntegrableOn
            (fun _ : M ↦ |α (sub j) - α (sub l)| ^ p) Ω₀ dV :=
          integrableOn_const hΩ₀.measure_lt_top.ne
        calc ∫ x in Ω₀, |vSeq j x - vSeq l x| ^ p ∂dV
            ≤ ∫ x in Ω₀, 2 ^ p * (|(vSeq j x - vSeq l x) - (α (sub j) - α (sub l))| ^ p +
                |α (sub j) - α (sub l)| ^ p) ∂dV :=
              integral_mono hint_vdiff ((hint_p1.add hint_const).const_mul (2 ^ p)) hpt
          _ = 2 ^ p * ((∫ x in Ω₀, |(vSeq j x - vSeq l x) - (α (sub j) - α (sub l))| ^ p ∂dV) +
                dV.real Ω₀ * |α (sub j) - α (sub l)| ^ p) := by
              rw [integral_const_mul, integral_add hint_p1 hint_const,
                setIntegral_const, smul_eq_mul]
          _ ≤ 2 ^ p * (C_P * (2 ^ p *
                ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq j) x - r x‖ ^ p ∂dV) +
                  ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq l) x - r x‖ ^ p ∂dV)) +
                dV.real Ω₀ * |α (sub j) - α (sub l)| ^ p) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (hpoinc_pair (sub j) (sub l)) le_rfl) (by positivity)
          _ < 2 ^ p * (C_P * (2 ^ p * (δ₁ + δ₁)) +
                dV.real Ω₀ * (ε / (2 * 2 ^ p * dV.real Ω₀))) := by
              refine mul_lt_mul_of_pos_left (add_lt_add ?_ ?_) (by positivity)
              · exact mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_left (add_lt_add (hN₁ j hj₁) (hN₁ l hl₁)) (by positivity))
                  hC_P
              · exact mul_lt_mul_of_pos_left hα_pow hΩ₀_rpos
          _ = ε := by
              have hCne : C_P ≠ 0 := hC_P.ne'
              have h2ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
              have hΩ₀ne : dV.real Ω₀ ≠ 0 := hΩ₀_rpos.ne'
              dsimp only [δ₁]
              field_simp [hCne, h2ne, hΩ₀ne]
              ring
      exact exists_neumann_and_capacity_of_cauchy_on_omega hp hh hu_loc hu_tr hu_dir
        hΩ hΩ_mono hΩ_cov hr_dir hr_meas hmin hvSeq_cpt hv_int hv_tendsto hcauchy₀
  · -- Empty manifold `IsEmpty M`
    have hEmpty : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨0, 0, ?_, ?_⟩
    · rw [memNeumannHarmonicSpace_iff, isWeakPLaplaceNeumannSolution_iff,
        hasBoundedDirichletIntegral_iff]
      refine ⟨⟨HasWeakMGradientLoc.zero p hp0, fun φ _ ↦ ?_⟩, ?_⟩
      · exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ hEmpty.elim x)
      · exact (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p) dV).ae_eq
          (Eventually.of_forall fun x ↦ hEmpty.elim x)
    · have hcap0 :
          manifoldRelCapacity p (h - 0) (gh - 0) ((𝓡∂ (n + 1)).boundary M) ≤ 0 := by
        rw [manifoldRelCapacity_def, relCapacity_def]
        refine iSup₂_le fun K _ ↦ iSup_le fun _ ↦ ?_
        rw [compactRelCapacity_def]
        have htr0 : EqOnCompactTrace p K 0 0 (h - 0) (gh - 0) :=
          eqOnCompactTrace_iff.mpr ⟨univ, isOpen_univ, subset_univ K,
            (MemW1pZeroRel.zero p hp0 univ K).congr_ae
              (Eventually.of_forall fun x ↦ hEmpty.elim x)
              (Eventually.of_forall fun x ↦ hEmpty.elim x)⟩
        refine iInf₂_le_of_le 0 0
          (iInf₂_le_of_le (MemW1pZeroOn.zero p hp0 univ) htr0 ?_)
        simp [Real.zero_rpow hp0.ne']
      exact hcap0.trans_lt ENNReal.zero_lt_top

end Papers.arxiv_2302_13366
