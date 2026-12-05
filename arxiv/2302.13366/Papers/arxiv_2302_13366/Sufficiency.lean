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

public import Papers.arxiv_2302_13366.Poincare
public import Papers.arxiv_2302_13366.TraceAndCapacity
public import Papers.arxiv_2302_13366.Variational

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sufficiency Direction of Theorem 2.1 for the `p`-Laplacian Dirichlet Problem

This module formalizes the sufficiency direction of Theorem 2.1 (`\label{t2.1}`,
`main.tex:925–1124`) of S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions of the
Dirichlet problem for `p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`):

If there exists a Neumann `p`-harmonic function `(w, gw) ∈ ℌ` (`MemNeumannHarmonicSpace p w gw`)
such that the relative variational `p`-capacity of the manifold boundary satisfies
`manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤` (`\eqref{t2.1.1}`), then
the Dirichlet problem (1.1)–(1.3) with boundary data `(h, gh) ∈ W_{p, loc}^1(M)` admits a weak
solution `(u, gu)` (`IsDirichletPLaplaceSolution p h gh u gu`).

## Proof overview

1. **Boundaryless case (`∂M = ∅`)**: when the boundary is empty, `M \ ∂M = M`, so `(w, gw) ∈ ℌ`
   itself is interior `p`-harmonic with bounded Dirichlet integral and vacuously satisfies the
   Dirichlet trace condition `w|_{∂M} = h`.
2. **Step 1 (`main.tex:927–1068`)**: when `∂M ≠ ∅`, we take an exhaustion `Ω_i` of `M` by
   pre-compact Lipschitz domains intersecting `∂M` (`Ω_0 ∩ ∂M ≠ ∅`) and compact boundary slices
   `K_i = closure (Ω_i) ∩ ∂M`. Choosing capacity-minimizing functions `(φ_i, gφ_i) ∈ W̊_p^1(M)` with
   `φ_i|_{K_i} = h - w` and `∫_M ‖gφ_i‖^p dV < cap_{h - w}(∂M) + 1 / 2^i`, we extract Mazur convex
   combinations `(r_m, gr_m)` whose gradients converge strongly in `L^p(M)` to `r₁`. The boundary
   Poincaré–Friedrichs inequality on `Ω_0` and Lemma 2.1 on `Ω_i` imply that `r_m` is
   `L^p(Ω_i)`-Cauchy for every `i`, yielding a limit `(u₁, r₁) ∈ W_{p, loc}^1(M)` with bounded
   Dirichlet integral and boundary trace `u₁|_{∂M} = h - w` (`\eqref{pt2.1.10}`).
3. **Step 2 (`main.tex:1071–1124`)**: we choose a minimizing sequence `ψ_i ∈ C_0^∞(M \ ∂M)` for
   `φ ↦ ∫_M ‖r₁ + gw - ∇φ‖^p dV` and extract Mazur convex combinations `ρ_m ∈ C_0^∞(M \ ∂M)` whose
   gradients converge in `L^p(M)` to `r₀`. By the boundary Poincaré–Friedrichs inequality on `Ω_0`
   and Lemma 2.1 on `Ω_i`, `ρ_m` converges in `W_{p, loc}^1(M)` to `(u₀, r₀)` with `u₀|_{∂M} = 0`
   and minimal Dirichlet integral for `u := u₁ + w - u₀`, `gu := r₁ + gw - r₀`. By the variational
   principle, `(u, gu)` solves Problem (1.1)–(1.3).

## Main declarations

* `exists_isDirichletPLaplaceSolution_of_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top`:
  **Theorem 2.1 (Sufficiency)** (`\label{t2.1}`, `main.tex:925–1124`).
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

local instance instIsManifoldOneSufficiency : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsContinuousRiemannianBundleSufficiency :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Dirichlet Integral Closure and `L^p` Norm Continuity Helpers -/

private lemma HasBoundedDirichletIntegral.integrable_rpow [LindelofSpace M] {p : ℝ} (hp : 0 < p)
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasBoundedDirichletIntegral p g) :
    Integrable (fun x ↦ ‖g x‖ ^ p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h0 := (hasBoundedDirichletIntegral_iff.mp hg).integrable_norm_rpow
    hpE0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h0
  exact h0.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (norm_nonneg (g x))])

private lemma HasBoundedDirichletIntegral.neg [LindelofSpace M] {p : ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasBoundedDirichletIntegral p g) :
    HasBoundedDirichletIntegral p (-g) := by
  rw [hasBoundedDirichletIntegral_iff]
  exact (hasBoundedDirichletIntegral_iff.mp hg).ae_eq
    (Eventually.of_forall fun x ↦ by simp)

private lemma HasBoundedDirichletIntegral.smul [LindelofSpace M] {p : ℝ} (c : ℝ)
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasBoundedDirichletIntegral p g) :
    HasBoundedDirichletIntegral p (c • g) := by
  rw [hasBoundedDirichletIntegral_iff]
  exact ((hasBoundedDirichletIntegral_iff.mp hg).const_mul |c|).ae_eq
    (Eventually.of_forall fun x ↦ by simp [norm_smul])

private lemma HasBoundedDirichletIntegral.add_of_aestronglyMeasurable [LindelofSpace M]
    {p : ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hm₁ : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₁ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hm₂ : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₂ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg₁ : HasBoundedDirichletIntegral p g₁)
    (hg₂ : HasBoundedDirichletIntegral p g₂) :
    HasBoundedDirichletIntegral p (g₁ + g₂) := by
  rw [hasBoundedDirichletIntegral_iff]
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖(g₁ + g₂) x‖) dV := by
    have heq : (fun x ↦ ‖(g₁ + g₂) x‖) =
        fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (g₁ x) +
          globalBorelFrame (n := n) (M := M) x (g₂ x)‖ := by
      ext x; simp [← map_add]
    rw [heq]
    exact (hm₁.add hm₂).norm
  refine ((hasBoundedDirichletIntegral_iff.mp hg₁).add
    (hasBoundedDirichletIntegral_iff.mp hg₂)).of_le hmeas (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact norm_add_le (g₁ x) (g₂ x)

private lemma HasBoundedDirichletIntegral.sub_of_aestronglyMeasurable [LindelofSpace M]
    {p : ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hm₁ : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₁ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hm₂ : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g₂ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg₁ : HasBoundedDirichletIntegral p g₁)
    (hg₂ : HasBoundedDirichletIntegral p g₂) :
    HasBoundedDirichletIntegral p (g₁ - g₂) := by
  have hm₂_neg : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x ((-g₂) x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x ((-g₂) x)) =
        fun x ↦ -globalBorelFrame (n := n) (M := M) x (g₂ x) := by
      ext x; simp
    rw [heq]; exact hm₂.neg
  simpa only [sub_eq_add_neg] using
    hg₁.add_of_aestronglyMeasurable hm₁ hm₂_neg hg₂.neg

private lemma memLp_norm_mgradient_of_isSmoothCompactSupport [LindelofSpace M]
    {p : ℝ} {φ : M → ℝ} (hφ : IsSmoothCompactSupport (n := n) φ) :
    HasBoundedDirichletIntegral p (mgradient (𝓡∂ (n + 1)) φ) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφs, hφc⟩
  have hg_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    continuous_norm_mgradient (hφs.of_le (by decide))
  have hg_supp : HasCompactSupport (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    hφc.mono' fun x hx ↦ by_contra fun hnot ↦ hx <| by
      have hgrad0 : mgradient (𝓡∂ (n + 1)) φ x = 0 :=
        mgradient_eq_zero_iff.2 <|
          (notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq.trans mvfderiv_zero
      simp [hgrad0]
  exact hasBoundedDirichletIntegral_iff.mpr (hg_cont.memLp_of_hasCompactSupport hg_supp)

/-- Continuity of the `L^p(M)` Dirichlet energy `g ↦ ∫_M ‖v - g‖^p dV` along a sequence `gSeq`
satisfying `∫_M ‖gSeq m - r‖^p dV → 0` (`1 < p`). -/
private lemma tendsto_integral_norm_sub_rpow_of_tendsto [LindelofSpace M]
    {p : ℝ} (hp : 1 < p)
    {v r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hv_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (v x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hv_dir : HasBoundedDirichletIntegral p v)
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_dir : HasBoundedDirichletIntegral p r)
    (hg_meas : ∀ m, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq m x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg_dir : ∀ m, HasBoundedDirichletIntegral p (gSeq m))
    (htend : Tendsto (fun m ↦ ∫ x, ‖gSeq m x - r x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, ‖v x - gSeq m x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop
      (𝓝 (∫ x, ‖v x - r x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
  let _ := TauCeti.Manifold.fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htoFrame {w : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
      (hw_m : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (w x)) dV)
      (hw_d : HasBoundedDirichletIntegral p w) :
      MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (w x)) pE dV := by
    refine (hasBoundedDirichletIntegral_iff.mp hw_d).of_le hw_m (Eventually.of_forall fun x ↦ ?_)
    rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
  have hvF := htoFrame hv_meas hv_dir
  have hrF := htoFrame hr_meas hr_dir
  have hgF (m : ℕ) := htoFrame (hg_meas m) (hg_dir m)
  let V_lp : Lp (ModelE n) pE dV := hvF.toLp _
  let R_lp : Lp (ModelE n) pE dV := hrF.toLp _
  let G_lp (m : ℕ) : Lp (ModelE n) pE dV := (hgF m).toLp _
  have hsub_pow {w₁ w₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
      (hw₁ : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (w₁ x)) pE dV)
      (hw₂ : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (w₂ x)) pE dV) :
      ‖hw₁.toLp _ - hw₂.toLp _‖ ^ p = ∫ x, ‖w₁ x - w₂ x‖ ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
      (hw₁.toLp _ - hw₂.toLp _)
    simp only [pE, ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hw₁.toLp _) (hw₂.toLp _), hw₁.coeFn_toLp,
      hw₂.coeFn_toLp] with x hsub h1_ae h2_ae
    change ‖(↑(hw₁.toLp _ - hw₂.toLp _) : M → ModelE n) x‖ ^ p = ‖w₁ x - w₂ x‖ ^ p
    rw [hsub, Pi.sub_apply, h1_ae, h2_ae, ← map_sub, LinearIsometryEquiv.norm_map]
  have hG_diff (m : ℕ) : ‖G_lp m - R_lp‖ ^ p = ∫ x, ‖gSeq m x - r x‖ ^ p ∂dV :=
    hsub_pow (hgF m) hrF
  have hG_norm : Tendsto (fun m ↦ ‖G_lp m - R_lp‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ (‖G_lp m - R_lp‖ ^ p) ^ (1 / p)) atTop (𝓝 (0 ^ (1 / p))) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity))
      exact hcont.tendsto.comp (htend.congr fun m ↦ (hG_diff m).symm)
    rw [Real.zero_rpow (by positivity)] at h1
    refine h1.congr fun m ↦ ?_
    rw [one_div]
    exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
  have hG_tend : Tendsto G_lp atTop (𝓝 R_lp) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hG_norm
  have hVG_tend : Tendsto (fun m ↦ ‖V_lp - G_lp m‖ ^ p) atTop (𝓝 (‖V_lp - R_lp‖ ^ p)) := by
    have hcont : Continuous (fun y : Lp (ModelE n) pE dV ↦ ‖V_lp - y‖ ^ p) :=
      (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hp0.le
    exact (hcont.tendsto R_lp).comp hG_tend
  dsimp only [V_lp, G_lp, R_lp] at hVG_tend
  rw [hsub_pow hvF hrF] at hVG_tend
  exact hVG_tend.congr fun m ↦ hsub_pow hvF (hgF m)

/-! ### 2. Exhaustion Limit and Boundary Trace Verification -/

/-- Common exhaustion convergence and trace limit theorem used in Steps 1 and 2 of the proof of
Theorem 2.1 (`main.tex:1010–1068, 1098–1108`): if `Ω : ℕ → Set M` is an exhaustion by pre-compact
Lipschitz domains with `(Ω 0 ∩ ∂M).Nonempty` and `(vSeq m, gvSeq m)` satisfies
`(vSeq k - ψ, gvSeq k - gψ) ∈ W̊_p^1(Ω (m + 1), closure (Ω m) ∩ ∂M)` for all `k ≥ m` while
`∫_M ‖gvSeq m - r‖^p dV → 0`, then `vSeq` converges in `W_{p, loc}^1(M)` to some `v : M → ℝ` with
weak gradient `r` and boundary trace `v|_{∂M} = ψ`. -/
private lemma exists_hasWeakMGradientLoc_and_hasBoundaryTrace_of_exhaustion
    [T2Space M] [SecondCountableTopology M]
    {p : ℝ} (hp : 1 < p)
    {Ω : ℕ → Set M}
    (hΩ : ∀ i, IsChartHalfBallUnion (n := n) (Ω i))
    (hΩ0_bd : (Ω 0 ∩ (𝓡∂ (n + 1)).boundary M).Nonempty)
    (hΩ_cl : ∀ i, closure (Ω i) ⊆ Ω (i + 1))
    (hΩ_mono : ∀ i, Ω i ⊆ Ω (i + 1))
    (hΩ_cov : (⋃ i, Ω i) = univ)
    {ψ : M → ℝ} {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hψ_loc : HasWeakMGradientLoc p ψ gψ)
    {vSeq : ℕ → M → ℝ} {gvSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hv_on : ∀ i m, HasWeakMGradientOn p (Ω i) (vSeq m) (gvSeq m))
    (hv_rel : ∀ m k, m ≤ k →
      MemW1pZeroRel p (Ω (m + 1)) (closure (Ω m) ∩ (𝓡∂ (n + 1)).boundary M)
        (vSeq k - ψ) (gvSeq k - gψ))
    {r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hr_dir : HasBoundedDirichletIntegral p r)
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_int : ∀ m, Integrable (fun x ↦ ‖gvSeq m x - r x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_tendsto : Tendsto (fun m ↦ ∫ x, ‖gvSeq m x - r x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    ∃ v : M → ℝ,
      HasWeakMGradientLoc p v r ∧ HasBoundaryTrace p v r ψ gψ := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΩ_monotone : Monotone Ω := monotone_nat_of_le_succ hΩ_mono
  let K (i : ℕ) : Set M := closure (Ω i) ∩ (𝓡∂ (n + 1)).boundary M
  obtain ⟨C₀, hC₀, hpoinc₀⟩ :=
    exists_poincare_zero_boundary_le_of_isChartHalfBallUnion hp.le (hΩ 0) hΩ0_bd
  have hdiff_rel0 (m l : ℕ) :
      MemW1pZeroRel p (Ω 0) (K 0) (vSeq m - vSeq l) (gvSeq m - gvSeq l) := by
    have hm0 : MemW1pZeroRel p (Ω 0) (K 0) (vSeq m - ψ) (gvSeq m - gψ) :=
      (hv_rel 0 m (Nat.zero_le m)).mono_set (hΩ_mono 0)
    have hl0 : MemW1pZeroRel p (Ω 0) (K 0) (vSeq l - ψ) (gvSeq l - gψ) :=
      (hv_rel 0 l (Nat.zero_le l)).mono_set (hΩ_mono 0)
    have hsub := hm0.sub hp0 hl0
    simpa only [sub_sub_sub_cancel_right] using hsub
  have hg_diff_le (i m l : ℕ) :
      ∫ x in Ω i, ‖gvSeq m x - gvSeq l x‖ ^ p ∂dV ≤
        2 ^ p * ((∫ x, ‖gvSeq m x - r x‖ ^ p ∂dV) + ∫ x, ‖gvSeq l x - r x‖ ^ p ∂dV) := by
    have hint_ml : IntegrableOn (fun x ↦ ‖gvSeq m x - gvSeq l x‖ ^ p) (Ω i) dV :=
      ((hv_on i m).sub hp0 (hv_on i l)).integrableOn_norm_rpow hp0
    have hdom : Integrable
        (fun x ↦ 2 ^ p * (‖gvSeq m x - r x‖ ^ p + ‖gvSeq l x - r x‖ ^ p)) dV :=
      ((hr_int m).add (hr_int l)).const_mul (2 ^ p)
    have hpt (x : M) :
        ‖gvSeq m x - gvSeq l x‖ ^ p ≤
          2 ^ p * (‖gvSeq m x - r x‖ ^ p + ‖gvSeq l x - r x‖ ^ p) := by
      have hid : gvSeq m x - gvSeq l x = (gvSeq m x - r x) + -(gvSeq l x - r x) := by abel
      have htri : ‖gvSeq m x - gvSeq l x‖ ≤ ‖gvSeq m x - r x‖ + ‖gvSeq l x - r x‖ := by
        rw [hid]; simpa only [norm_neg] using norm_add_le (gvSeq m x - r x) (-(gvSeq l x - r x))
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
    calc ∫ x in Ω i, ‖gvSeq m x - gvSeq l x‖ ^ p ∂dV
        ≤ ∫ x in Ω i, 2 ^ p * (‖gvSeq m x - r x‖ ^ p + ‖gvSeq l x - r x‖ ^ p) ∂dV :=
          integral_mono hint_ml hdom.integrableOn hpt
      _ ≤ ∫ x, 2 ^ p * (‖gvSeq m x - r x‖ ^ p + ‖gvSeq l x - r x‖ ^ p) ∂dV :=
          setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ by positivity)
      _ = 2 ^ p * ((∫ x, ‖gvSeq m x - r x‖ ^ p ∂dV) + ∫ x, ‖gvSeq l x - r x‖ ^ p ∂dV) := by
          rw [integral_const_mul, integral_add (hr_int m) (hr_int l)]
  have hcauchy (i : ℕ) : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
      ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p ∂dV < ε := by
    have hω_sub : Ω 0 ⊆ Ω i := hΩ_monotone (Nat.zero_le i)
    obtain ⟨C_i, hC_i, hpoinc_i⟩ :=
      exists_poincare_subset_mean_le_of_isChartHalfBallUnion hp.le (hΩ i) hω_sub
        (hΩ 0).measure_ne_zero
    let B₀ : ℝ := (dV.real (Ω 0)) ^ (p - 1)
    have hB₀_nn : 0 ≤ B₀ := Real.rpow_nonneg measureReal_nonneg (p - 1)
    let K_i : ℝ := C_i * (1 + B₀ * C₀) * (2 : ℝ) ^ p
    have hK_i_pos : 0 < K_i := by
      refine mul_pos (mul_pos hC_i ?_) (by positivity)
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hB₀_nn hC₀.le)
    intro ε hε
    have hδ : 0 < ε / (2 * K_i) := div_pos hε (mul_pos zero_lt_two hK_i_pos)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_tendsto (ε / (2 * K_i)) hδ
    have hN_lt (m : ℕ) (hm : N ≤ m) : ∫ x, ‖gvSeq m x - r x‖ ^ p ∂dV < ε / (2 * K_i) := by
      have h := hN m hm
      have hnn : 0 ≤ ∫ x, ‖gvSeq m x - r x‖ ^ p ∂dV :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      simpa [Real.dist_eq, abs_of_nonneg hnn] using h
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    have hml_on_i : HasWeakMGradientOn p (Ω i) (vSeq m - vSeq l) (gvSeq m - gvSeq l) :=
      (hv_on i m).sub hp0 (hv_on i l)
    have hml_on_0 : HasWeakMGradientOn p (Ω 0) (vSeq m - vSeq l) (gvSeq m - gvSeq l) :=
      (hv_on 0 m).sub hp0 (hv_on 0 l)
    have h0_bound : ∫ x in Ω 0, |vSeq m x - vSeq l x| ^ p ∂dV ≤
        C₀ * ∫ x in Ω 0, ‖gvSeq m x - gvSeq l x‖ ^ p ∂dV :=
      hpoinc₀ (vSeq m - vSeq l) (gvSeq m - gvSeq l) (hdiff_rel0 m l)
    have hmean_bound : |∫ x in Ω 0, (vSeq m x - vSeq l x) ∂dV| ^ p ≤
        B₀ * (C₀ * ∫ x in Ω 0, ‖gvSeq m x - gvSeq l x‖ ^ p ∂dV) :=
      (rpow_abs_setIntegral_le_measureReal_rpow_mul hp.le (hΩ 0).measure_lt_top
        hml_on_0.memLp_u).trans (mul_le_mul_of_nonneg_left h0_bound hB₀_nn)
    set E_ml : ℝ := (∫ x, ‖gvSeq m x - r x‖ ^ p ∂dV) + ∫ x, ‖gvSeq l x - r x‖ ^ p ∂dV
    calc ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p ∂dV
        ≤ C_i * ((∫ x in Ω i, ‖gvSeq m x - gvSeq l x‖ ^ p ∂dV) +
            |∫ x in Ω 0, (vSeq m x - vSeq l x) ∂dV| ^ p) :=
          hpoinc_i (vSeq m - vSeq l) (gvSeq m - gvSeq l) hml_on_i
      _ ≤ C_i * ((2 ^ p * E_ml) + B₀ * (C₀ * (2 ^ p * E_ml))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hg_diff_le i m l)
              (hmean_bound.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hg_diff_le 0 m l) hC₀.le) hB₀_nn))) hC_i.le
      _ = K_i * E_ml := by dsimp only [K_i]; ring
      _ < K_i * (ε / (2 * K_i) + ε / (2 * K_i)) :=
          mul_lt_mul_of_pos_left (add_lt_add (hN_lt m hm) (hN_lt l hl)) hK_i_pos
      _ = ε := by field_simp [hK_i_pos.ne']; ring
  obtain ⟨v, hv_loc, hv_on_Ω, hv_int_Ω, hv_conv_Ω, _⟩ :=
    exists_hasWeakMGradientLoc_of_cauchy_on_exhaustion hp (fun i ↦ (hΩ i).isOpen) hΩ_mono hΩ_cov
      hv_on hr_dir hr_meas hr_int hr_tendsto hcauchy
  refine ⟨v, hv_loc, ?_⟩
  have htr_Km (m : ℕ) : EqOnCompactTrace p (K m) v r ψ gψ := by
    have hψ_on : HasWeakMGradientOn p (Ω (m + 1)) ψ gψ :=
      hasWeakMGradientLoc_iff.mp hψ_loc (Ω (m + 1)) (hΩ (m + 1)).isOpen
        (hΩ (m + 1)).isCompact_closure
    have hvψ_on : HasWeakMGradientOn p (Ω (m + 1)) (v - ψ) (r - gψ) :=
      (hv_on_Ω (m + 1)).sub hp0 hψ_on
    let uShift (j : ℕ) : M → ℝ := vSeq (j + m) - ψ
    let gShift (j : ℕ) : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := gvSeq (j + m) - gψ
    have hmem_shift (j : ℕ) : MemW1pZeroRel p (Ω (m + 1)) (K m) (uShift j) (gShift j) :=
      hv_rel m (j + m) (Nat.le_add_left m j)
    have hu_eq (j : ℕ) (x : M) :
        |uShift j x - (v - ψ) x| ^ p = |vSeq (j + m) x - v x| ^ p := by
      dsimp only [uShift, Pi.sub_apply]
      rw [sub_sub_sub_cancel_right]
    have hg_eq (j : ℕ) (x : M) :
        ‖gShift j x - (r - gψ) x‖ ^ p = ‖gvSeq (j + m) x - r x‖ ^ p := by
      dsimp only [gShift, Pi.sub_apply]
      rw [sub_sub_sub_cancel_right]
    have hint_u_shift (j : ℕ) :
        IntegrableOn (fun x ↦ |uShift j x - (v - ψ) x| ^ p) (Ω (m + 1)) dV := by
      simp_rw [hu_eq j]
      exact hv_int_Ω (m + 1) (j + m)
    have hint_g_shift (j : ℕ) :
        IntegrableOn (fun x ↦ ‖gShift j x - (r - gψ) x‖ ^ p) (Ω (m + 1)) dV := by
      simp_rw [hg_eq j]
      exact (hr_int (j + m)).integrableOn
    have hconv_u_shift :
        Tendsto (fun j ↦ ∫ x in Ω (m + 1), |uShift j x - (v - ψ) x| ^ p ∂dV) atTop (𝓝 0) := by
      simp_rw [hu_eq]
      exact (hv_conv_Ω (m + 1)).comp (tendsto_add_atTop_nat m)
    have hconv_g_shift :
        Tendsto (fun j ↦ ∫ x in Ω (m + 1), ‖gShift j x - (r - gψ) x‖ ^ p ∂dV) atTop (𝓝 0) := by
      simp_rw [hg_eq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hr_tendsto.comp (tendsto_add_atTop_nat m))
        (fun _ ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (fun j ↦ setIntegral_le_integral (hr_int (j + m))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    have hrel_lim : MemW1pZeroRel p (Ω (m + 1)) (K m) (v - ψ) (r - gψ) :=
      MemW1pZeroRel.of_tendsto hp0 hvψ_on.memLp_u hvψ_on.memLp_norm_g
        hmem_shift hint_u_shift hint_g_shift hconv_u_shift hconv_g_shift
    exact eqOnCompactTrace_iff.mpr
      ⟨Ω (m + 1), (hΩ (m + 1)).isOpen, inter_subset_left.trans (hΩ_cl m), hrel_lim⟩
  rw [hasBoundaryTrace_iff_forall_isCompact_eqOnCompactTrace hp0 hv_loc hψ_loc]
  intro Kc hKc hKc_bd
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover Ω (fun i ↦ (hΩ i).isOpen)
    (by rw [hΩ_cov]; exact subset_univ Kc)
  let m : ℕ := t.sup id
  have hKc_Km : Kc ⊆ K m := by
    refine subset_inter ?_ hKc_bd
    refine (ht.trans ?_).trans subset_closure
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i, hit, hxi⟩
    exact hΩ_monotone (Finset.le_sup (f := id) hit) hxi
  exact (htr_Km m).mono hKc_Km

/-! ### 3. Step 1: Boundary-Trace Extension `(u₁, r₁)` (`main.tex:927–1068`) -/

/-- **Step 1 of Theorem 2.1 Sufficiency** (`main.tex:927–1068`): given an exhaustion `Ω` of `M` by
pre-compact Lipschitz domains with `(Ω 0 ∩ ∂M).Nonempty` and `(ψ, gψ) ∈ W_{p, loc}^1(M)` with
`manifoldRelCapacity p ψ gψ ∂M < ⊤`, there exists `(u₁, r₁) ∈ W_{p, loc}^1(M)` with bounded
Dirichlet integral and boundary trace `u₁|_{∂M} = ψ` (`\eqref{pt2.1.10}`). -/
private lemma exists_boundary_trace_extension_of_manifoldRelCapacity_lt_top
    [T2Space M] [SecondCountableTopology M]
    {p : ℝ} (hp : 1 < p)
    {Ω : ℕ → Set M}
    (hΩ : ∀ i, IsChartHalfBallUnion (n := n) (Ω i))
    (hΩ0_bd : (Ω 0 ∩ (𝓡∂ (n + 1)).boundary M).Nonempty)
    (hΩ_cl : ∀ i, closure (Ω i) ⊆ Ω (i + 1))
    (hΩ_mono : ∀ i, Ω i ⊆ Ω (i + 1))
    (hΩ_cov : (⋃ i, Ω i) = univ)
    {ψ : M → ℝ} {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hψ_loc : HasWeakMGradientLoc p ψ gψ)
    (hcap : manifoldRelCapacity p ψ gψ ((𝓡∂ (n + 1)).boundary M) < ⊤) :
    ∃ (u₁ : M → ℝ) (r₁ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientLoc p u₁ r₁ ∧
      HasBoundedDirichletIntegral p r₁ ∧
      HasBoundaryTrace p u₁ r₁ ψ gψ := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΩ_monotone : Monotone Ω := monotone_nat_of_le_succ hΩ_mono
  let K (i : ℕ) : Set M := closure (Ω i) ∩ (𝓡∂ (n + 1)).boundary M
  have hbd_closed : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := (∞ : ℕ∞ω)) (by decide)
  have hK_cpt (i : ℕ) : IsCompact (K i) :=
    (hΩ i).isCompact_closure.inter_right hbd_closed
  have hK_bd (i : ℕ) : K i ⊆ (𝓡∂ (n + 1)).boundary M := inter_subset_right
  have hK_mono {i j : ℕ} (hij : i ≤ j) : K i ⊆ K j :=
    inter_subset_inter_left _ (closure_mono (hΩ_monotone hij))
  set C_cap : ℝ := (manifoldRelCapacity p ψ gψ ((𝓡∂ (n + 1)).boundary M)).toReal
  have hC_cap_nn : 0 ≤ C_cap := ENNReal.toReal_nonneg
  have hex_φ (i : ℕ) : ∃ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      MemW1pZeroOn p univ φ gφ ∧
      EqOnCompactTrace p (K i) φ gφ ψ gψ ∧
      ∫ x, ‖gφ x‖ ^ p ∂dV ≤ C_cap + 1 := by
    have hle : compactRelCapacity p ψ gψ (K i) univ ≤
        manifoldRelCapacity p ψ gψ ((𝓡∂ (n + 1)).boundary M) := by
      rw [manifoldRelCapacity_def]
      exact compactRelCapacity_le_relCapacity (hK_cpt i) (hK_bd i)
    have hlt : compactRelCapacity p ψ gψ (K i) univ < ENNReal.ofReal (C_cap + 1) := by
      calc compactRelCapacity p ψ gψ (K i) univ
          ≤ manifoldRelCapacity p ψ gψ ((𝓡∂ (n + 1)).boundary M) := hle
        _ = ENNReal.ofReal C_cap := (ENNReal.ofReal_toReal hcap.ne).symm
        _ < ENNReal.ofReal (C_cap + 1) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one C_cap)
    rw [compactRelCapacity_def] at hlt
    simp only [iInf_lt_iff] at hlt
    rcases hlt with ⟨φ, gφ, hφ_mem, hφ_tr, hφ_int_lt⟩
    rw [Measure.restrict_univ] at hφ_int_lt
    have hint_le : ∫ x, ‖gφ x‖ ^ p ∂dV ≤ C_cap + 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hφ_int_lt |>.le
    exact ⟨φ, gφ, hφ_mem, hφ_tr, hint_le⟩
  choose φSeq gφSeq hφ_mem hφ_tr hφ_bdd using hex_φ
  have hφ_meas (i : ℕ) : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gφSeq i x)) dV :=
    (hφ_mem i).hasWeakMGradientLoc.aestronglyMeasurable_globalBorelFrame hp0
  have hφ_lp (i : ℕ) : MemLp (fun x ↦ ‖gφSeq i x‖) (ENNReal.ofReal p) dV :=
    (hφ_mem i).memLp_norm_g
  obtain ⟨r₁, rSeq, grSeq, hr₁_dir, hr₁_meas, hcomb, hr₁_int, hr₁_tendsto⟩ :=
    exists_mazur_convex_combination_gradient_tendsto hp hφ_meas hφ_lp hφ_bdd
  have hrSeq_mem (m : ℕ) : MemW1pZeroOn p univ (rSeq m) (grSeq m) := by
    rcases hcomb m with ⟨S, w_c, _, _, _, _, hr_eq, hgr_eq⟩
    rw [hr_eq, hgr_eq]
    exact MemW1pZeroOn.finset_sum_smul hp0 S w_c φSeq gφSeq fun i _ ↦ hφ_mem i
  have hrSeq_tr (m : ℕ) : EqOnCompactTrace p (K m) (rSeq m) (grSeq m) ψ gψ := by
    rcases hcomb m with ⟨S, w_c, _, hS_ge, _, hw_sum, hr_eq, hgr_eq⟩
    rw [hr_eq, hgr_eq]
    exact EqOnCompactTrace.convex_combination hp0 S w_c hw_sum φSeq gφSeq
      fun i hi ↦ (hφ_tr i).mono (hK_mono (hS_ge i hi))
  have hrSeq_rel (m k : ℕ) (hmk : m ≤ k) :
      MemW1pZeroRel p (Ω (m + 1)) (K m) (rSeq k - ψ) (grSeq k - gψ) :=
    EqOnCompactTrace.memW1pZeroRel_of_isCompact_closure hp0 (hK_cpt m)
      (hΩ (m + 1)).isCompact_closure (hrSeq_mem k).hasWeakMGradientLoc hψ_loc
      ((hrSeq_tr k).mono (hK_mono hmk))
  obtain ⟨u₁, hu₁_loc, hu₁_tr⟩ :=
    exists_hasWeakMGradientLoc_and_hasBoundaryTrace_of_exhaustion hp hΩ hΩ0_bd hΩ_cl hΩ_mono
      hΩ_cov hψ_loc (fun i m ↦ (hrSeq_mem m).hasWeakMGradientOn (Ω i)) hrSeq_rel
      hr₁_dir hr₁_meas hr₁_int hr₁_tendsto
  exact ⟨u₁, r₁, hu₁_loc, hr₁_dir, hu₁_tr⟩

/-! ### 4. Step 2: Variational Projection `(u₀, r₀)` over `C_0^∞(M \ ∂M)` (`main.tex:1071–1124`) -/

/-- **Step 2 of Theorem 2.1 Sufficiency** (`main.tex:1071–1124`): given an exhaustion `Ω` of `M` by
pre-compact Lipschitz domains with `(Ω 0 ∩ ∂M).Nonempty` and `(v, gv) ∈ W_{p, loc}^1(M)` with
bounded Dirichlet integral, minimizing `φ ↦ ∫_M ‖gv - ∇φ‖^p dV` over `φ ∈ C_0^∞(M \ ∂M)` yields
`(u₀, r₀) ∈ W_{p, loc}^1(M)` with bounded Dirichlet integral, `u₀|_{∂M} = 0`, and
`IsWeakPLaplaceHarmonicInterior p (v - u₀) (gv - r₀)`. -/
private lemma exists_interior_variational_projection
    [T2Space M] [SecondCountableTopology M]
    {p : ℝ} (hp : 1 < p)
    {Ω : ℕ → Set M}
    (hΩ : ∀ i, IsChartHalfBallUnion (n := n) (Ω i))
    (hΩ0_bd : (Ω 0 ∩ (𝓡∂ (n + 1)).boundary M).Nonempty)
    (hΩ_cl : ∀ i, closure (Ω i) ⊆ Ω (i + 1))
    (hΩ_mono : ∀ i, Ω i ⊆ Ω (i + 1))
    (hΩ_cov : (⋃ i, Ω i) = univ)
    {v : M → ℝ} {gv : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hv_loc : HasWeakMGradientLoc p v gv)
    (hgv_dir : HasBoundedDirichletIntegral p gv) :
    ∃ (u₀ : M → ℝ) (r₀ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientLoc p u₀ r₀ ∧
      HasBoundedDirichletIntegral p r₀ ∧
      HasBoundaryTrace p u₀ r₀ 0 0 ∧
      IsWeakPLaplaceHarmonicInterior p (v - u₀) (gv - r₀) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgv_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gv x)) dV :=
    hv_loc.aestronglyMeasurable_globalBorelFrame hp0
  have hgv_int : Integrable (fun x ↦ ‖gv x‖ ^ p) dV := hgv_dir.integrable_rpow hp0
  let SubInt := {φ : M → ℝ // IsSmoothCompactSupportInterior (n := n) φ}
  have hzero_int : IsSmoothCompactSupportInterior (n := n) (0 : M → ℝ) :=
    isSmoothCompactSupportInterior_iff.mpr
      (isSmoothCompactSupportOn_iff.mp
        (IsSmoothCompactSupportOn.zero (n := n) ((𝓡∂ (n + 1)).interior M)))
  let _ : Nonempty SubInt := ⟨⟨0, hzero_int⟩⟩
  let E (φ : M → ℝ) : ℝ := ∫ x, ‖gv x - mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV
  have hE_nonneg (φ : M → ℝ) : 0 ≤ E φ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hE_bdd : BddBelow (range fun φ : SubInt ↦ E φ.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact hE_nonneg φ.1
  let I₀ : ℝ := ⨅ φ : SubInt, E φ.1
  have hI₀_le {φ : M → ℝ} (hφ : IsSmoothCompactSupportInterior (n := n) φ) : I₀ ≤ E φ :=
    ciInf_le hE_bdd ⟨φ, hφ⟩
  have hex_ψ (i : ℕ) : ∃ ψ : M → ℝ,
      IsSmoothCompactSupportInterior (n := n) ψ ∧ E ψ < I₀ + (1 / 2 : ℝ) ^ i := by
    have hlt : I₀ < I₀ + (1 / 2 : ℝ) ^ i := lt_add_of_pos_right I₀ (by positivity)
    obtain ⟨⟨ψ, hψ⟩, hψ_lt⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨ψ, hψ, hψ_lt⟩
  choose ψSeq hψ_int hψ_lt using hex_ψ
  have hψ_sm (i : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ψSeq i) :=
    (isSmoothCompactSupportInterior_iff.mp (hψ_int i)).1
  have hψ_meas (i : ℕ) : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (ψSeq i) x)) dV :=
    aestronglyMeasurable_globalBorelFrame_mgradient ((hψ_sm i).of_le (by decide)) dV
  have hψ_dir (i : ℕ) :
      HasBoundedDirichletIntegral p (mgradient (𝓡∂ (n + 1)) (ψSeq i)) :=
    memLp_norm_mgradient_of_isSmoothCompactSupport (hψ_int i).isSmoothCompactSupport
  have hψ_lp (i : ℕ) :
      MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖) (ENNReal.ofReal p) dV :=
    hasBoundedDirichletIntegral_iff.mp (hψ_dir i)
  have hE_int (i : ℕ) :
      Integrable (fun x ↦ ‖gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p) dV :=
    (hgv_dir.sub_of_aestronglyMeasurable hgv_meas (hψ_meas i) (hψ_dir i)).integrable_rpow hp0
  have hψ_bdd (i : ℕ) :
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p ∂dV ≤
        2 ^ p * ((∫ x, ‖gv x‖ ^ p ∂dV) + (I₀ + 1)) := by
    have hint_i : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p) dV :=
      (hψ_dir i).integrable_rpow hp0
    have hdom : Integrable
        (fun x ↦ 2 ^ p * (‖gv x‖ ^ p + ‖gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p)) dV :=
      (hgv_int.add (hE_int i)).const_mul (2 ^ p)
    have hpt (x : M) :
        ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p ≤
          2 ^ p * (‖gv x‖ ^ p + ‖gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p) := by
      have hid : mgradient (𝓡∂ (n + 1)) (ψSeq i) x =
          gv x + -(gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x) := by abel
      have htri : ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ≤
          ‖gv x‖ + ‖gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ := by
        nth_rw 1 [hid]
        simpa only [norm_neg] using norm_add_le (gv x) (-(gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x))
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
    have hpow_le : (1 / 2 : ℝ) ^ i ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p ∂dV
        ≤ ∫ x, 2 ^ p * (‖gv x‖ ^ p + ‖gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x‖ ^ p) ∂dV :=
          integral_mono hint_i hdom hpt
      _ = 2 ^ p * ((∫ x, ‖gv x‖ ^ p ∂dV) + E (ψSeq i)) := by
          rw [integral_const_mul, integral_add hgv_int (hE_int i)]
      _ ≤ 2 ^ p * ((∫ x, ‖gv x‖ ^ p ∂dV) + (I₀ + 1)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl ((hψ_lt i).le.trans (add_le_add_right hpow_le I₀)))
            (by positivity)
  obtain ⟨r₀, ρSeq, gρSeq, hr₀_dir, hr₀_meas, hcomb₀, hr₀_int, hr₀_tendsto⟩ :=
    exists_mazur_convex_combination_gradient_tendsto hp hψ_meas hψ_lp hψ_bdd
  have hρ_int (m : ℕ) : IsSmoothCompactSupportInterior (n := n) (ρSeq m) := by
    rcases hcomb₀ m with ⟨S, w_c, _, _, _, _, hρ_eq, _⟩
    rw [hρ_eq]
    exact IsSmoothCompactSupportInterior.finset_sum_smul S w_c ψSeq fun i _ ↦ hψ_int i
  have hgρ_eq_mgrad (m : ℕ) : gρSeq m = mgradient (𝓡∂ (n + 1)) (ρSeq m) := by
    rcases hcomb₀ m with ⟨S, w_c, _, _, _, _, hρ_eq, hgρ_eq⟩
    rw [hρ_eq, hgρ_eq]
    exact (mgradient_finset_sum_smul S w_c ψSeq fun i _ ↦ (hψ_sm i).of_le (by decide)).symm
  have hρ_w1p0 (m : ℕ) : MemW1pZeroInterior p (ρSeq m) (gρSeq m) := by
    rw [hgρ_eq_mgrad m, memW1pZeroInterior_iff]
    exact MemW1pZeroOn.of_isSmoothCompactSupportOn hp0 (hρ_int m).isSmoothCompactSupportOn
  have hρ_meas (m : ℕ) : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gρSeq m x)) dV := by
    rw [hgρ_eq_mgrad m]
    exact aestronglyMeasurable_globalBorelFrame_mgradient
      (((isSmoothCompactSupportInterior_iff.mp (hρ_int m)).1).of_le (by decide)) dV
  have hρ_dir (m : ℕ) : HasBoundedDirichletIntegral p (gρSeq m) := by
    rw [hgρ_eq_mgrad m]
    exact memLp_norm_mgradient_of_isSmoothCompactSupport (hρ_int m).isSmoothCompactSupport
  have hρ_rel (m k : ℕ) (_ : m ≤ k) :
      MemW1pZeroRel p (Ω (m + 1)) (closure (Ω m) ∩ (𝓡∂ (n + 1)).boundary M)
        (ρSeq k - 0) (gρSeq k - 0) := by
    simpa only [sub_zero] using
      (hρ_w1p0 k).memW1pZeroRel_of_subset_boundary (inter_subset_right)
  obtain ⟨u₀, hu₀_loc, hu₀_tr⟩ :=
    exists_hasWeakMGradientLoc_and_hasBoundaryTrace_of_exhaustion hp hΩ hΩ0_bd hΩ_cl hΩ_mono
      hΩ_cov (HasWeakMGradientLoc.zero p hp0)
      (fun i m ↦ (memW1pZeroInterior_iff.mp (hρ_w1p0 m)).hasWeakMGradientOn (Ω i))
      hρ_rel hr₀_dir hr₀_meas hr₀_int hr₀_tendsto
  have hE_ρ_le (m : ℕ) :
      ∫ x, ‖gv x - gρSeq m x‖ ^ p ∂dV ≤ I₀ + (1 / 2 : ℝ) ^ m := by
    rcases hcomb₀ m with ⟨S, w_c, _, hS_ge, hw_nn, hw_sum, _, hgρ_eq⟩
    have hsub_meas (i : ℕ) (_ : i ∈ S) : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x
          (gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x)) dV := by
      have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x
          (gv x - mgradient (𝓡∂ (n + 1)) (ψSeq i) x)) =
          fun x ↦ globalBorelFrame (n := n) (M := M) x (gv x) -
            globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (ψSeq i) x) := by
        ext x; simp [map_sub]
      rw [heq]; exact hgv_meas.sub (hψ_meas i)
    have hconv := (convex_comb_dirichlet_sub_le (n := n) (M := M) hp.le S w_c hw_nn hw_sum
      gv (fun i ↦ mgradient (𝓡∂ (n + 1)) (ψSeq i)) hsub_meas (fun i _ ↦ hE_int i)).2
    rw [← hgρ_eq] at hconv
    refine hconv.trans ?_
    calc ∑ i ∈ S, w_c i * E (ψSeq i)
        ≤ ∑ i ∈ S, w_c i * (I₀ + (1 / 2 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i hi)
          have hpow_mono : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (hS_ge i hi)
          exact (hψ_lt i).le.trans (add_le_add_right hpow_mono I₀)
      _ = I₀ + (1 / 2 : ℝ) ^ m := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  have hgu_le_I₀ : ∫ x, ‖(gv - r₀) x‖ ^ p ∂dV ≤ I₀ := by
    have htend1 := tendsto_integral_norm_sub_rpow_of_tendsto hp hgv_meas hgv_dir
      hr₀_meas hr₀_dir hρ_meas hρ_dir hr₀_tendsto
    have htend2 : Tendsto (fun m : ℕ ↦ I₀ + (1 / 2 : ℝ) ^ m) atTop (𝓝 I₀) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact le_of_tendsto_of_tendsto' htend1 htend2 hE_ρ_le
  have hI₀_le_var (φ : M → ℝ) (hφ : IsSmoothCompactSupportInterior (n := n) φ) (t : ℝ) :
      I₀ ≤ ∫ x, ‖(gv - r₀) x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV := by
    let vt : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
      fun x ↦ gv x + t • mgradient (𝓡∂ (n + 1)) φ x
    have hφ_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ :=
      (isSmoothCompactSupportInterior_iff.mp hφ).1
    have hφ_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) φ x)) dV :=
      aestronglyMeasurable_globalBorelFrame_mgradient (hφ_sm.of_le (by decide)) dV
    have hvt_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (vt x)) dV := by
      have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x (vt x)) =
          fun x ↦ globalBorelFrame (n := n) (M := M) x (gv x) +
            t • globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) φ x) := by
        ext x; simp [vt, map_add, map_smul]
      rw [heq]; exact hgv_meas.add (hφ_meas.const_smul t)
    have hφ_dir : HasBoundedDirichletIntegral p (mgradient (𝓡∂ (n + 1)) φ) :=
      memLp_norm_mgradient_of_isSmoothCompactSupport hφ.isSmoothCompactSupport
    have htφ_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x ((t • mgradient (𝓡∂ (n + 1)) φ) x)) dV := by
      have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x
          ((t • mgradient (𝓡∂ (n + 1)) φ) x)) =
          fun x ↦ t • globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) φ x) := by
        ext x; simp [map_smul]
      rw [heq]; exact hφ_meas.const_smul t
    have hvt_dir : HasBoundedDirichletIntegral p vt :=
      hgv_dir.add_of_aestronglyMeasurable hgv_meas htφ_meas (hφ_dir.smul t)
    have htend_vt := tendsto_integral_norm_sub_rpow_of_tendsto hp hvt_meas hvt_dir
      hr₀_meas hr₀_dir hρ_meas hρ_dir hr₀_tendsto
    have hge_m (m : ℕ) : I₀ ≤ ∫ x, ‖vt x - gρSeq m x‖ ^ p ∂dV := by
      have hdiff_int : IsSmoothCompactSupportInterior (n := n) (ρSeq m - t • φ) := by
        rw [isSmoothCompactSupportInterior_iff, ← isSmoothCompactSupportOn_iff]
        exact (hρ_int m).isSmoothCompactSupportOn.sub (hφ.isSmoothCompactSupportOn.smul t)
      have hgrad_diff (x : M) :
          vt x - gρSeq m x = gv x - mgradient (𝓡∂ (n + 1)) (ρSeq m - t • φ) x := by
        have hρ_md : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (ρSeq m) :=
          (((isSmoothCompactSupportInterior_iff.mp (hρ_int m)).1).of_le (by decide)).mdifferentiable
            one_ne_zero
        have htφ_md : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (t • φ) := by
          have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (t • φ) := by
            change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 ((fun _ : M ↦ t) * φ)
            exact contMDiff_const.mul (hφ_sm.of_le (by decide))
          exact hsm.mdifferentiable one_ne_zero
        have hsub_eq : ρSeq m - t • φ = ρSeq m + (-1 : ℝ) • (t • φ) := by
          ext y; simp [sub_eq_add_neg]
        rw [hgρ_eq_mgrad m, hsub_eq,
          mgradient_add hρ_md (by
            change MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) ((fun _ : M ↦ (-1 : ℝ)) * (t • φ))
            exact (contMDiff_const.mdifferentiable one_ne_zero).mul htφ_md),
          mgradient_smul, mgradient_smul]
        dsimp only [vt, Pi.add_apply, Pi.smul_apply]
        rw [neg_one_smul]
        abel
      simp_rw [hgrad_diff]
      exact hI₀_le hdiff_int
    have hgoal_eq : (∫ x, ‖vt x - r₀ x‖ ^ p ∂dV) =
        ∫ x, ‖(gv - r₀) x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [vt, Pi.sub_apply]
      rw [sub_add_eq_add_sub]
    rw [← hgoal_eq]
    exact ge_of_tendsto' htend_vt hge_m
  have hgu_dir : HasBoundedDirichletIntegral p (gv - r₀) :=
    hgv_dir.sub_of_aestronglyMeasurable hgv_meas hr₀_meas hr₀_dir
  have hharm : IsWeakPLaplaceHarmonicInterior p (v - u₀) (gv - r₀) :=
    isWeakPLaplaceHarmonicInterior_of_isMin_dirichlet hp (hv_loc.sub hp0 hu₀_loc) hgu_dir
      fun φ hφ t ↦ hgu_le_I₀.trans (hI₀_le_var φ hφ t)
  exact ⟨u₀, r₀, hu₀_loc, hr₀_dir, hu₀_tr, hharm⟩

/-! ### 5. Theorem 2.1 Sufficiency (`\label{t2.1}`, `main.tex:925–1124`) -/

/-- **Theorem 2.1 (Sufficiency)** (`\label{t2.1}`, `main.tex:925–1124`): if there exists
`(w, gw) ∈ ℌ` (`MemNeumannHarmonicSpace p w gw`) such that
`manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤` (`\eqref{t2.1.1}`),
then Problem (1.1)–(1.3) has a solution `(u, gu)` (`IsDirichletPLaplaceSolution p h gh u gu`). -/
theorem exists_isDirichletPLaplaceSolution_of_memNeumannHarmonicSpace_manifoldRelCapacity_lt_top
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {p : ℝ} (hp : 1 < p) {h w : M → ℝ}
    {gh gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hh : HasWeakMGradientLoc p h gh)
    (hw : MemNeumannHarmonicSpace p w gw)
    (hcap : manifoldRelCapacity p (h - w) (gh - gw) ((𝓡∂ (n + 1)).boundary M) < ⊤) :
    ∃ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      IsDirichletPLaplaceSolution p h gh u gu := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases memNeumannHarmonicSpace_iff.mp hw with ⟨hw_neum, hw_dir⟩
  have hw_loc : HasWeakMGradientLoc p w gw :=
    (isWeakPLaplaceNeumannSolution_iff.mp hw_neum).1
  by_cases hbd_ne : ((𝓡∂ (n + 1)).boundary M).Nonempty
  · obtain ⟨x₀, hx₀_bd⟩ := hbd_ne
    obtain ⟨Ω, hΩ, hx₀_Ω0, hΩ_cl, hΩ_mono, hΩ_cov⟩ :=
      exists_exhaustion_isChartHalfBallUnion (n := n) x₀
    have hΩ0_bd : (Ω 0 ∩ (𝓡∂ (n + 1)).boundary M).Nonempty := ⟨x₀, hx₀_Ω0, hx₀_bd⟩
    obtain ⟨u₁, r₁, hu₁_loc, hr₁_dir, hu₁_tr⟩ :=
      exists_boundary_trace_extension_of_manifoldRelCapacity_lt_top hp hΩ hΩ0_bd hΩ_cl hΩ_mono
        hΩ_cov (hh.sub hp0 hw_loc) hcap
    have hr₁_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (r₁ x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      hu₁_loc.aestronglyMeasurable_globalBorelFrame hp0
    have hgw_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (gw x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      hw_loc.aestronglyMeasurable_globalBorelFrame hp0
    have hr₁w_dir : HasBoundedDirichletIntegral p (r₁ + gw) :=
      hr₁_dir.add_of_aestronglyMeasurable hr₁_meas hgw_meas hw_dir
    obtain ⟨u₀, r₀, hu₀_loc, hr₀_dir, hu₀_tr, hharm⟩ :=
      exists_interior_variational_projection hp hΩ hΩ0_bd hΩ_cl hΩ_mono hΩ_cov
        (hu₁_loc.add hp0 hw_loc) hr₁w_dir
    have hr₀_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (r₀ x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      hu₀_loc.aestronglyMeasurable_globalBorelFrame hp0
    have hr₁w_meas : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x ((r₁ + gw) x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      (hu₁_loc.add hp0 hw_loc).aestronglyMeasurable_globalBorelFrame hp0
    have hgu_dir : HasBoundedDirichletIntegral p (r₁ + gw - r₀) :=
      hr₁w_dir.sub_of_aestronglyMeasurable hr₁w_meas hr₀_meas hr₀_dir
    have htr : HasBoundaryTrace p (u₁ + w - u₀) (r₁ + gw - r₀) h gh := by
      have h1 := (hu₁_tr.add hp0 (HasBoundaryTrace.refl hp0 w gw)).sub hp0 hu₀_tr
      simpa only [sub_add_cancel, sub_zero] using h1
    exact ⟨u₁ + w - u₀, r₁ + gw - r₀,
      isDirichletPLaplaceSolution_iff.mpr ⟨hharm, htr, hgu_dir⟩⟩
  · have hbd_empty : (𝓡∂ (n + 1)).boundary M = ∅ := not_nonempty_iff_eq_empty.mp hbd_ne
    have hint_univ : (𝓡∂ (n + 1)).interior M = univ := by
      rw [← ModelWithCorners.compl_boundary, hbd_empty, compl_empty]
    have htr : HasBoundaryTrace p w gw h gh := by
      refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
      rcases isSmoothCompactSupport_iff.mp hψ with ⟨hψs, hψc⟩
      have hψ_int : IsSmoothCompactSupportInterior (n := n) ψ :=
        isSmoothCompactSupportInterior_iff.mpr
          ⟨hψs, hψc, by rw [hint_univ]; exact subset_univ _⟩
      exact MemW1pZeroInterior.of_hasWeakMGradientLoc_mul_right hp0 (hw_loc.sub hp0 hh) hψ_int
    exact ⟨w, gw, isDirichletPLaplaceSolution_iff.mpr
      ⟨hw_neum.isWeakPLaplaceHarmonicInterior, htr, hw_dir⟩⟩

end Papers.arxiv_2302_13366
