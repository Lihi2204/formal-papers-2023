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

public import Papers.arxiv_2302_13366.Defs

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Boundary Trace Equivalence and Variational `p`-Capacity Properties

This module formalizes Section 1 (lines 156–344) of S. M. Bakiev and A. A. Kon'kov, *"On the
existence of solutions of the Dirichlet problem for `p`-Laplacian on Riemannian manifolds"*
(`arXiv:2302.13366v1`):

1. Smooth compactly supported cutoff constructions on Riemannian manifolds with boundary modeled on
   `𝓡∂ (n + 1)`.
2. Multiplication of domain and local Sobolev functions by smooth functions, and algebraic and
   topological closure properties of `MemW1pZeroRel`, `MemW1pZeroOn`, `MemW1pZeroInterior`,
   `EqOnCompactTrace`, and `HasBoundaryTrace`.
3. **Proposition 1.1** (`hasBoundaryTrace_iff_forall_isCompact_eqOnCompactTrace`): a function
   `u ∈ W_{p, loc}^1(M)` satisfies the boundary condition `u|_{∂M} = h` (Equation (1.2)) if and
   only if `u|_K = h` (Equation (1.4)) holds for every compact subset `K ⊆ ∂M`.
4. **Properties (a), (b), and (c)** of the relative variational `p`-capacity
   `cap_ψ(K, Ω)` and `cap_ψ(E, Ω)` (monotonicity, homogeneity, and `1/p`-power subadditivity).
-/

public section
noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

/-! ### 1. Smooth Compactly Supported Cutoffs -/
section SmoothCutoffs

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
/-- For any compact set `K ⊆ M` contained in an open set `U ⊆ M`, there exist a precompact open set
`W` with `K ⊆ W` and `closure W ⊆ U` and a smooth cutoff `ψ ∈ C_0^∞(U)` with `0 ≤ ψ ≤ 1` such that
`ψ = 1` on a neighborhood of `closure W` and `1 - ψ ∈ C_0^∞(M, K)`. -/
theorem exists_isSmoothCompactSupportOn_eq_one_nhds [T2Space M] [SecondCountableTopology M]
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (W : Set M) (ψ : M → ℝ),
      IsOpen W ∧ IsCompact (closure W) ∧ K ⊆ W ∧ closure W ⊆ U ∧
      IsSmoothCompactSupportOn (n := n) U ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ (closure W), ψ x = 1) ∧ (∀ x ∈ closure W, ψ x = 1) ∧
      IsSmoothVanishingNear (n := n) K (fun x ↦ 1 - ψ x) := by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  obtain ⟨L₁, hL₁c, hKL₁, hL₁U⟩ := exists_compact_between hK hU hKU
  let W : Set M := interior L₁; have hWo : IsOpen W := isOpen_interior
  have hW_sub : closure W ⊆ L₁ := (closure_mono interior_subset).trans hL₁c.isClosed.closure_eq.le
  have hWc : IsCompact (closure W) := hL₁c.of_isClosed_subset isClosed_closure hW_sub
  have hKW : K ⊆ W := hKL₁; have hWU : closure W ⊆ U := hW_sub.trans hL₁U
  obtain ⟨L₂, hL₂c, hWL₂, hL₂U⟩ := exists_compact_between hWc hU hWU
  obtain ⟨f, hf1, hf0, hfIcc⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ (n + 1)) (n := (⊤ : ℕ∞))
      isClosed_closure hWL₂
  let ψ : M → ℝ := f
  have hsupp_L₂ : support ψ ⊆ L₂ := fun x hx ↦ by_contra fun hnot ↦ hx (hf0 x hnot)
  have htsupp_L₂ : tsupport ψ ⊆ L₂ := (closure_mono hsupp_L₂).trans hL₂c.isClosed.closure_eq.le
  have hψc : HasCompactSupport ψ := hL₂c.of_isClosed_subset (isClosed_tsupport ψ) htsupp_L₂
  have hψ_on : IsSmoothCompactSupportOn (n := n) U ψ :=
    isSmoothCompactSupportOn_iff.mpr ⟨f.contMDiff, hψc, htsupp_L₂.trans hL₂U⟩
  have hψ_cl : ∀ x ∈ closure W, ψ x = 1 := fun x hx ↦ hf1.self_of_nhdsSet _ hx
  have h1_sub : IsSmoothVanishingNear (n := n) K (fun x ↦ 1 - ψ x) :=
    isSmoothVanishingNear_iff.mpr ⟨contMDiff_const.sub f.contMDiff, W, hWo, hKW,
      fun x hx ↦ by simp [hψ_cl x (subset_closure hx)]⟩
  exact ⟨W, ψ, hWo, hWc, hKW, hWU, hψ_on, fun x ↦ hfIcc x, hf1, hψ_cl, h1_sub⟩

end SmoothCutoffs

/-! ### 2. Smooth Multiplication & Algebraic Properties in Sobolev Spaces -/
section SobolevAndCapacity

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] [LindelofSpace M] in
private lemma ae_restrict_of_forall_closure {U : Set M} {μ : Measure M} {P : M → Prop}
    (h : ∀ x ∈ closure U, P x) : ∀ᵐ x ∂μ.restrict U, P x :=
  ((ae_restrict_iff' isClosed_closure.measurableSet).mpr (Eventually.of_forall h)).filter_mono
    (ae_mono (Measure.restrict_mono subset_closure le_rfl))
omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private lemma mgradient_eq_zero_of_notMem_tsupport {ψ : M → ℝ} {x : M}
    (hx : x ∉ tsupport ψ) : mgradient (𝓡∂ (n + 1)) ψ x = 0 :=
  mgradient_eq_zero_iff.mpr <|
    (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans mvfderiv_zero
/-- Core helper multiplying an `L^p(U)` smooth-approximation pair `(u, gu)` on a set `U` with
compact closure by a smooth function `ψ`, tracking the approximating sequence `ψ * φ k`. -/
private lemma mul_contMDiff_approx_on_isCompact_closure
    {p : ℝ} (hp : 0 < p) {U : Set M} (hU : IsCompact (closure U))
    {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_lp : MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ)
    {φ : ℕ → M → ℝ} (hφ : ∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k))
    (hint_u : ∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemLp (fun x ↦ ψ x * u x) (ENNReal.ofReal p)
        ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
      MemLp (fun x ↦ ‖ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x‖) (ENNReal.ofReal p)
        ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
      (∀ k, IntegrableOn (fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ k, IntegrableOn
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun k ↦ ∫ x in U, |(ψ * φ k) x - (ψ x * u x)| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in U,
        ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M; set μ := dV.restrict U
  set gψu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
    fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x
  obtain ⟨C₀, hC₀⟩ := hU.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let Cψ : ℝ := max C₀ 0; have hCψ_nn : 0 ≤ Cψ := le_max_right C₀ 0
  have hψ_le : ∀ x ∈ closure U, |ψ x| ≤ Cψ := fun x hx ↦
    (Real.norm_eq_abs (ψ x) ▸ hC₀ x hx).trans (le_max_left C₀ 0)
  have hgψ_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) ψ x‖) :=
    continuous_norm_mgradient (hψ.of_le (by decide))
  obtain ⟨C₁, hC₁⟩ := hU.exists_bound_of_continuousOn hgψ_cont.continuousOn
  let Cg : ℝ := max C₁ 0; have hCg_nn : 0 ≤ Cg := le_max_right C₁ 0
  have hgψ_le : ∀ x ∈ closure U, ‖mgradient (𝓡∂ (n + 1)) ψ x‖ ≤ Cg := fun x hx ↦ by
    have h1 := hC₁ x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left C₁ 0)
  have hψu_meas : AEStronglyMeasurable (fun x ↦ ψ x * u x) μ :=
    hψ.continuous.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable
  have hψu_lp : MemLp (fun x ↦ ψ x * u x) (ENNReal.ofReal p) μ := by
    refine (hu_lp.const_mul Cψ).of_le hψu_meas (ae_restrict_of_forall_closure fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCψ_nn]
    exact mul_le_mul_of_nonneg_right (hψ_le x hx) (abs_nonneg (u x))
  have hu_bound (k : ℕ) {x : M} (hx : x ∈ closure U) :
      |(ψ * φ k) x - (ψ x * u x)| ^ p ≤ Cψ ^ p * |φ k x - u x| ^ p := by
    dsimp only [Pi.mul_apply]; rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hψ_le x hx) hp.le) (Real.rpow_nonneg (abs_nonneg _) p)
  have hg_bound (k : ℕ) {x : M} (hx : x ∈ closure U) :
      ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x - gψu x‖ ^ p ≤
        2 ^ p * (Cψ ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p +
          Cg ^ p * |φ k x - u x| ^ p) := by
    have hmd_ψ := (hψ.of_le (by decide)).mdifferentiable one_ne_zero
    have hmd_φ := ((hφ k).of_le (by decide)).mdifferentiable one_ne_zero
    have hmul := congrFun (mgradient_mul hmd_ψ hmd_φ) x
    dsimp only [gψu] at hmul ⊢; rw [hmul]
    have hsplit :
        (ψ x • mgradient (𝓡∂ (n + 1)) (φ k) x + φ k x • mgradient (𝓡∂ (n + 1)) ψ x) -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) =
        ψ x • (mgradient (𝓡∂ (n + 1)) (φ k) x - gu x) +
          (φ k x - u x) • mgradient (𝓡∂ (n + 1)) ψ x := by rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have htri :
        ‖ψ x • (mgradient (𝓡∂ (n + 1)) (φ k) x - gu x) +
          (φ k x - u x) • mgradient (𝓡∂ (n + 1)) ψ x‖ ≤
        Cψ * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ + Cg * |φ k x - u x| := by
      calc ‖ψ x • (mgradient (𝓡∂ (n + 1)) (φ k) x - gu x) +
            (φ k x - u x) • mgradient (𝓡∂ (n + 1)) ψ x‖
          ≤ ‖ψ x • (mgradient (𝓡∂ (n + 1)) (φ k) x - gu x)‖ +
              ‖(φ k x - u x) • mgradient (𝓡∂ (n + 1)) ψ x‖ := norm_add_le _ _
        _ = |ψ x| * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ +
              |φ k x - u x| * ‖mgradient (𝓡∂ (n + 1)) ψ x‖ := by simp [norm_smul]
        _ ≤ Cψ * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ + Cg * |φ k x - u x| :=
            add_le_add (mul_le_mul_of_nonneg_right (hψ_le x hx) (norm_nonneg _))
              (by rw [mul_comm Cg]; exact mul_le_mul_of_nonneg_left (hgψ_le x hx) (abs_nonneg _))
    calc ‖ψ x • (mgradient (𝓡∂ (n + 1)) (φ k) x - gu x) +
          (φ k x - u x) • mgradient (𝓡∂ (n + 1)) ψ x‖ ^ p
        ≤ (Cψ * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ + Cg * |φ k x - u x|) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp.le
      _ ≤ 2 ^ p * ((Cψ * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖) ^ p +
            (Cg * |φ k x - u x|) ^ p) :=
          add_rpow_le_two_rpow_mul_add_rpow (by positivity) (by positivity) hp.le
      _ = 2 ^ p * (Cψ ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p +
            Cg ^ p * |φ k x - u x| ^ p) := by
          rw [Real.mul_rpow hCψ_nn (norm_nonneg _), Real.mul_rpow hCg_nn (abs_nonneg _)]
  have hint_u_mul (k : ℕ) : IntegrableOn (fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p) U dV := by
    have hdom : Integrable (fun x ↦ Cψ ^ p * |φ k x - u x| ^ p) μ := (hint_u k).const_mul (Cψ ^ p)
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
    have hmeas : AEStronglyMeasurable (fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p) μ :=
      hcont.comp_aestronglyMeasurable
        ((hψ.mul (hφ k)).continuous.aestronglyMeasurable.sub hψu_meas)
    refine hdom.mono' hmeas (ae_restrict_of_forall_closure fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hu_bound k hx
  have hG_u : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gu x)) μ :=
    aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient hp
      (fun k ↦ (hφ k).of_le (by decide)) hint_g hconv_g
  have hG_ψ : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) ψ x)) μ :=
    aestronglyMeasurable_globalBorelFrame_mgradient (hψ.of_le (by decide)) μ
  have hG_ψu : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gψu x)) μ := by
    have heq : (fun x ↦ globalBorelFrame (n := n) (M := M) x (gψu x)) =
        fun x ↦ ψ x • globalBorelFrame (n := n) (M := M) x (gu x) +
          u x • globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) ψ x) := by
      ext x; simp [gψu]
    rw [heq]; exact (hψ.continuous.aestronglyMeasurable.smul hG_u).add
      (hu_lp.aestronglyMeasurable.smul hG_ψ)
  have hint_g_mul (k : ℕ) :
      IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x - gψu x‖ ^ p) U dV := by
    have hdom : Integrable
        (fun x ↦ 2 ^ p * (Cψ ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p +
          Cg ^ p * |φ k x - u x| ^ p)) μ :=
      (((hint_g k).const_mul (Cψ ^ p)).add ((hint_u k).const_mul (Cg ^ p))).const_mul (2 ^ p)
    have hG_k : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (ψ * φ k) x)) μ :=
      aestronglyMeasurable_globalBorelFrame_mgradient ((hψ.mul (hφ k)).of_le (by decide)) μ
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x - gψu x‖ ^ p) μ := by
      have heq : (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x - gψu x‖ ^ p) =
          fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (ψ * φ k) x) -
            globalBorelFrame (n := n) (M := M) x (gψu x)‖ ^ p := by ext x; simp [← map_sub]
      rw [heq]
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖v‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
      exact hcont.comp_aestronglyMeasurable (hG_k.sub hG_ψu)
    refine hdom.mono' hmeas (ae_restrict_of_forall_closure fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hg_bound k hx
  have hgψu_lp : MemLp (fun x ↦ ‖gψu x‖) (ENNReal.ofReal p) μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖gψu x‖) μ := by
      have heq : (fun x ↦ ‖gψu x‖) =
          fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (gψu x)‖ := by ext x; simp
      rw [heq]; exact hG_ψu.norm
    refine ((hg_lp.const_mul Cψ).add (hu_lp.norm.const_mul Cg)).of_le hmeas
      (ae_restrict_of_forall_closure fun x hx ↦ ?_)
    dsimp only [gψu, Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc ‖ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x‖
        ≤ ‖ψ x • gu x‖ + ‖u x • mgradient (𝓡∂ (n + 1)) ψ x‖ := norm_add_le _ _
      _ = |ψ x| * ‖gu x‖ + ‖u x‖ * ‖mgradient (𝓡∂ (n + 1)) ψ x‖ := by simp [norm_smul]
      _ ≤ Cψ * ‖gu x‖ + Cg * ‖u x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hψ_le x hx) (norm_nonneg _))
            (by rw [mul_comm Cg]; exact mul_le_mul_of_nonneg_left (hgψ_le x hx) (norm_nonneg _))
  refine ⟨hψu_lp, hgψu_lp, hint_u_mul, hint_g_mul, ?_, ?_⟩
  · have hlim : Tendsto (fun k ↦ Cψ ^ p * ∫ x, |φ k x - u x| ^ p ∂μ) atTop (𝓝 0) := by
      simpa using hconv_u.const_mul (Cψ ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (fun k ↦ ?_)
    calc ∫ x, |(ψ * φ k) x - (ψ x * u x)| ^ p ∂μ
        ≤ ∫ x, Cψ ^ p * |φ k x - u x| ^ p ∂μ :=
          integral_mono_ae (hint_u_mul k) ((hint_u k).const_mul (Cψ ^ p))
            (ae_restrict_of_forall_closure fun _ hx ↦ hu_bound k hx)
      _ = Cψ ^ p * ∫ x, |φ k x - u x| ^ p ∂μ := integral_const_mul _ _
  · have hlim : Tendsto
        (fun k ↦ 2 ^ p * (Cψ ^ p * (∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p ∂μ) +
          Cg ^ p * ∫ x, |φ k x - u x| ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using
        ((hconv_g.const_mul (Cψ ^ p)).add (hconv_u.const_mul (Cg ^ p))).const_mul (2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun k ↦ ?_)
    have hdom_k : Integrable
        (fun x ↦ 2 ^ p * (Cψ ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p +
          Cg ^ p * |φ k x - u x| ^ p)) μ :=
      (((hint_g k).const_mul (Cψ ^ p)).add ((hint_u k).const_mul (Cg ^ p))).const_mul (2 ^ p)
    calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x - gψu x‖ ^ p ∂μ
        ≤ ∫ x, 2 ^ p * (Cψ ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p +
            Cg ^ p * |φ k x - u x| ^ p) ∂μ :=
          integral_mono_ae (hint_g_mul k) hdom_k
            (ae_restrict_of_forall_closure fun _ hx ↦ hg_bound k hx)
      _ = 2 ^ p * (Cψ ^ p * (∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p ∂μ) +
            Cg ^ p * ∫ x, |φ k x - u x| ^ p ∂μ) := by
          rw [integral_const_mul,
            integral_add ((hint_g k).const_mul (Cψ ^ p)) ((hint_u k).const_mul (Cg ^ p)),
            integral_const_mul, integral_const_mul]
/-- Multiplying `(u, gu) ∈ W_p^1(U)` on the left by a smooth function `ψ ∈ C^∞(M)` on a domain `U`
with compact closure yields `(ψ u, ψ • gu + u • ∇ψ) ∈ W_p^1(U)`. -/
theorem HasWeakMGradientOn.mul_contMDiff_left {p : ℝ} (hp : 0 < p) {U : Set M}
    (hU : IsCompact (closure U)) {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientOn p U u gu) (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) :
    HasWeakMGradientOn p U (fun x ↦ ψ x * u x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) := by
  rcases hasWeakMGradientOn_iff.mp hu with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  obtain ⟨hψu_lp, hgψu_lp, hint_u_mul, hint_g_mul, hconv_u_mul, hconv_g_mul⟩ :=
    mul_contMDiff_approx_on_isCompact_closure hp hU hu_lp hg_lp hψ hφ hint_u hint_g hconv_u hconv_g
  exact hasWeakMGradientOn_iff.mpr
    ⟨hψu_lp, hgψu_lp, fun k ↦ ψ * φ k, fun k ↦ hψ.mul (hφ k),
      hint_u_mul, hint_g_mul, hconv_u_mul, hconv_g_mul⟩
/-- Multiplying `(u, gu) ∈ W_p^1(U)` on the right by a smooth function `ψ ∈ C^∞(M)` on a domain `U`
with compact closure yields `(u ψ, ψ • gu + u • ∇ψ) ∈ W_p^1(U)`. -/
theorem HasWeakMGradientOn.mul_contMDiff_right {p : ℝ} (hp : 0 < p) {U : Set M}
    (hU : IsCompact (closure U)) {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientOn p U u gu) (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) :
    HasWeakMGradientOn p U (fun x ↦ u x * ψ x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) := by
  simpa only [mul_comm (ψ _)] using hu.mul_contMDiff_left hp hU hψ
/-- Helper lifting an `L^p(tsupport ψ)` approximation of `(ψ u, ψ • gu + u • ∇ψ)` by `ψ * φ k` to
global `L^p(M)` convergence when `ψ` has compact support. -/
private lemma global_approx_of_tsupport_approx {p : ℝ} (hp : 0 < p)
    {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hψs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (hu_K : HasWeakMGradientOn p (tsupport ψ) u gu)
    {φ : ℕ → M → ℝ} (hφ : ∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k))
    (hint_u : ∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) (tsupport ψ)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p)
      (tsupport ψ) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun k ↦ ∫ x in tsupport ψ, |φ k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x in tsupport ψ, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gu x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemLp (fun x ↦ ψ x * u x) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
      MemLp (fun x ↦ ‖ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x‖) (ENNReal.ofReal p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
      (∀ k, Integrable (fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ k, Integrable
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun k ↦ ∫ x, |(ψ * φ k) x - (ψ x * u x)| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x,
        ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M; set K := tsupport ψ
  have hK_closed : IsClosed K := isClosed_tsupport ψ
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_cl : IsCompact (closure K) := by rwa [hK_closed.closure_eq]
  obtain ⟨hψu_K, hgψu_K, hint_u_K, hint_g_K, hconv_u_K, hconv_g_K⟩ :=
    mul_contMDiff_approx_on_isCompact_closure hp hK_cl hu_K.memLp_u hu_K.memLp_norm_g
      hψs hφ hint_u hint_g hconv_u hconv_g
  have h_ind_u : K.indicator (fun x ↦ ψ x * u x) = fun x ↦ ψ x * u x := by
    ext x; by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have h_ind_g :
      K.indicator (fun x ↦ ‖ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x‖) =
        fun x ↦ ‖ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x‖ := by
    ext x; by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
        mgradient_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero, add_zero, norm_zero]
  have h_ind_du (k : ℕ) :
      K.indicator (fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p) =
        fun x ↦ |(ψ * φ k) x - (ψ x * u x)| ^ p := by
    ext x; by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · dsimp only [Pi.mul_apply]; rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
        zero_mul, zero_mul, sub_zero, abs_zero, Real.zero_rpow hp.ne']
  have h_ind_dg (k : ℕ) :
      K.indicator
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p) =
        fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ * φ k) x -
          (ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x)‖ ^ p := by
    ext x; by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · have hmd_ψ := (hψs.of_le (by decide)).mdifferentiable one_ne_zero
      have hmd_φ := ((hφ k).of_le (by decide)).mdifferentiable one_ne_zero
      have hmul := congrFun (mgradient_mul hmd_ψ hmd_φ) x
      rw [indicator_of_notMem hx, hmul, image_eq_zero_of_notMem_tsupport hx,
        mgradient_eq_zero_of_notMem_tsupport hx]
      simp [Real.zero_rpow hp.ne']
  refine ⟨by rw [← h_ind_u, memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]; exact hψu_K,
    by rw [← h_ind_g, memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]; exact hgψu_K,
    fun k ↦ by rw [← h_ind_du k, integrable_indicator_iff hK_meas]; exact hint_u_K k,
    fun k ↦ by rw [← h_ind_dg k, integrable_indicator_iff hK_meas]; exact hint_g_K k,
    hconv_u_K.congr fun k ↦ by rw [← integral_indicator hK_meas, h_ind_du k],
    hconv_g_K.congr fun k ↦ by rw [← integral_indicator hK_meas, h_ind_dg k]⟩
private lemma memW1pZeroRel_of_global_approx {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    {φ : ℕ → M → ℝ} (hφ : ∀ k, IsSmoothVanishingNear (n := n) K (φ k))
    (hint_u : ∀ k, Integrable (fun x ↦ |φ k x - u x| ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun k ↦ ∫ x, |φ k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemW1pZeroRel p U K u g :=
  memW1pZeroRel_iff.mpr
    ⟨hu_lp.mono_measure Measure.restrict_le_self, hg_lp.mono_measure Measure.restrict_le_self,
      φ, hφ, fun k ↦ (hint_u k).integrableOn, fun k ↦ (hint_g k).integrableOn,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_u
        (fun _ ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
        (fun k ↦ setIntegral_le_integral (hint_u k)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_g
        (fun _ ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (fun k ↦ setIntegral_le_integral (hint_g k)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))⟩
/-- Multiplying `(u, gu) ∈ W_{p, loc}^1(M)` on the left by `ψ ∈ C_0^∞(Ω)` produces an element of
`W̊_p^1(Ω)`. -/
theorem MemW1pZeroOn.of_hasWeakMGradientLoc_mul_left [T2Space M]
    {p : ℝ} (hp : 0 < p) {Ω : Set M} {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientLoc p u gu) (hψ : IsSmoothCompactSupportOn (n := n) Ω ψ) :
    MemW1pZeroOn p Ω (fun x ↦ ψ x * u x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) := by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  rcases isSmoothCompactSupportOn_iff.mp hψ with ⟨hψs, hψc, _⟩
  obtain ⟨L, hLc, hKL, _⟩ := exists_compact_between hψc isOpen_univ (subset_univ (tsupport ψ))
  have hVc : IsCompact (closure (interior L)) :=
    hLc.of_isClosed_subset isClosed_closure
      ((closure_mono interior_subset).trans hLc.isClosed.closure_eq.le)
  have huK : HasWeakMGradientOn p (tsupport ψ) u gu :=
    (hasWeakMGradientLoc_iff.mp hu (interior L) isOpen_interior hVc).mono hKL
  rcases hasWeakMGradientOn_iff.mp huK with ⟨_, _, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  obtain ⟨hψu_lp, hgψu_lp, hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩ :=
    global_approx_of_tsupport_approx hp hψs hψc huK hφ hint_u hint_g hconv_u hconv_g
  exact memW1pZeroOn_iff.mpr
    ⟨hψu_lp, hgψu_lp, fun k ↦ ψ * φ k, fun k ↦ hψ.mul_left (hφ k),
      hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩
/-- Multiplying `(u, gu) ∈ W_{p, loc}^1(M)` on the right by `ψ ∈ C_0^∞(Ω)` produces an element of
`W̊_p^1(Ω)`. -/
theorem MemW1pZeroOn.of_hasWeakMGradientLoc_mul_right [T2Space M]
    {p : ℝ} (hp : 0 < p) {Ω : Set M} {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientLoc p u gu) (hψ : IsSmoothCompactSupportOn (n := n) Ω ψ) :
    MemW1pZeroOn p Ω (fun x ↦ u x * ψ x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) := by
  simpa only [mul_comm (ψ _)] using MemW1pZeroOn.of_hasWeakMGradientLoc_mul_left hp hu hψ
/-- Multiplying `(u, gu) ∈ W_{p, loc}^1(M)` on the left by `ψ ∈ C_0^∞(M \ ∂M)` produces an
element of `W̊_p^1(M \ ∂M)`. -/
theorem MemW1pZeroInterior.of_hasWeakMGradientLoc_mul_left [T2Space M]
    {p : ℝ} (hp : 0 < p) {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientLoc p u gu) (hψ : IsSmoothCompactSupportInterior (n := n) ψ) :
    MemW1pZeroInterior p (fun x ↦ ψ x * u x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) :=
  memW1pZeroInterior_iff.mpr
    (MemW1pZeroOn.of_hasWeakMGradientLoc_mul_left hp hu hψ.isSmoothCompactSupportOn)
/-- Multiplying `(u, gu) ∈ W_{p, loc}^1(M)` on the right by `ψ ∈ C_0^∞(M \ ∂M)` produces an
element of `W̊_p^1(M \ ∂M)`. -/
theorem MemW1pZeroInterior.of_hasWeakMGradientLoc_mul_right [T2Space M]
    {p : ℝ} (hp : 0 < p) {u ψ : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientLoc p u gu) (hψ : IsSmoothCompactSupportInterior (n := n) ψ) :
    MemW1pZeroInterior p (fun x ↦ u x * ψ x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) :=
  memW1pZeroInterior_iff.mpr
    (MemW1pZeroOn.of_hasWeakMGradientLoc_mul_right hp hu hψ.isSmoothCompactSupportOn)
/-- Every smooth compactly supported function `φ ∈ C_0^∞(Ω)` belongs to `W̊_p^1(Ω)`. -/
theorem MemW1pZeroOn.of_isSmoothCompactSupportOn {p : ℝ} (hp : 0 < p)
    {Ω : Set M} {φ : M → ℝ} (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) :
    MemW1pZeroOn p Ω φ (mgradient (𝓡∂ (n + 1)) φ) := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, _⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hφ_lp : MemLp φ (ENNReal.ofReal p) dV := hφs.continuous.memLp_of_hasCompactSupport hφc
  have hg_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    continuous_norm_mgradient (hφs.of_le (by decide))
  have hg_c : HasCompactSupport (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) :=
    hφc.mono' fun x hx ↦ by_contra fun hnot ↦
      hx (by simp [mgradient_eq_zero_of_notMem_tsupport hnot])
  have hg_lp : MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖) (ENNReal.ofReal p) dV :=
    hg_cont.memLp_of_hasCompactSupport hg_c
  refine memW1pZeroOn_iff.mpr ⟨hφ_lp, hg_lp, fun _ ↦ φ, fun _ ↦ hφ,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩ <;> simp [Real.zero_rpow hp.ne']
/-! #### Unified Closure Operations for `MemW1pZeroRel`, `MemW1pZeroOn`, `MemW1pZeroInterior` -/
private def HasClassMGradientApprox (p : ℝ) (μ : Measure M) (P : (M → ℝ) → Prop)
    (u : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemLp u (ENNReal.ofReal p) μ ∧ MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) μ ∧
    ∃ φ : ℕ → M → ℝ, (∀ k, P (φ k)) ∧
      (∀ k, Integrable (fun x ↦ |φ k x - u x| ^ p) μ) ∧
      (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) μ) ∧
      Tendsto (fun k ↦ ∫ x, |φ k x - u x| ^ p ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂μ) atTop (𝓝 0)
omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] [BorelSpace M] [LindelofSpace M] in
private lemma HasClassMGradientApprox.zero {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {P : (M → ℝ) → Prop} (hP0 : P 0) :
    HasClassMGradientApprox (n := n) (M := M) p μ P 0 0 := by
  have hzero_g : MemLp (fun x : M ↦ ‖(0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) x‖)
      (ENNReal.ofReal p) μ :=
    (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p) μ).ae_eq
      (Eventually.of_forall fun _ ↦ norm_zero.symm)
  refine ⟨MemLp.zero, hzero_g, fun _ ↦ 0, fun _ ↦ hP0,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩ <;> simp [mgradient_zero_apply, Real.zero_rpow hp.ne']
omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] [BorelSpace M] [LindelofSpace M] in
private lemma HasClassMGradientApprox.congr_ae {p : ℝ} {μ : Measure M} {P : (M → ℝ) → Prop}
    {u u' : M → ℝ} {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasClassMGradientApprox p μ P u g) (hu : u =ᵐ[μ] u') (hg : ∀ᵐ x ∂μ, g x = g' x) :
    HasClassMGradientApprox p μ P u' g' := by
  rcases h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  have hgnorm : (fun x ↦ ‖g x‖) =ᵐ[μ] fun x ↦ ‖g' x‖ := hg.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hu_diff (k : ℕ) : (fun x ↦ |φ k x - u x| ^ p) =ᵐ[μ] fun x ↦ |φ k x - u' x| ^ p :=
    hu.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hg_diff (k : ℕ) :
      (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) =ᵐ[μ]
        fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g' x‖ ^ p :=
    hg.mono fun _ hx ↦ by dsimp only; rw [hx]
  exact ⟨hu_lp.ae_eq hu, hg_lp.ae_eq hgnorm, φ, hφ,
    fun k ↦ (hint_u k).congr (hu_diff k), fun k ↦ (hint_g k).congr (hg_diff k),
    hconv_u.congr fun k ↦ integral_congr_ae (hu_diff k),
    hconv_g.congr fun k ↦ integral_congr_ae (hg_diff k)⟩
omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] [BorelSpace M] [LindelofSpace M] in
private lemma HasClassMGradientApprox.smul {p : ℝ} {μ : Measure M} {P : (M → ℝ) → Prop}
    (c : ℝ) (hP_smul : ∀ {φ}, P φ → P (c • φ))
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasClassMGradientApprox p μ P u g) :
    HasClassMGradientApprox p μ P (c • u) (c • g) := by
  rcases h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  have hgnorm_lp : MemLp (fun x ↦ ‖(c • g) x‖) (ENNReal.ofReal p) μ :=
    (hg_lp.const_mul |c|).ae_eq (Eventually.of_forall fun _ ↦ by simp [norm_smul])
  have hu_eq (k : ℕ) (x : M) :
      |(c • φ k) x - (c • u) x| ^ p = |c| ^ p * |φ k x - u x| ^ p := by
    change |c * φ k x - c * u x| ^ p = |c| ^ p * |φ k x - u x| ^ p
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hg_eq (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (c • φ k) x - (c • g) x‖ ^ p =
        |c| ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p := by
    rw [mgradient_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  refine ⟨hu_lp.const_smul c, hgnorm_lp, fun k ↦ c • φ k, fun k ↦ hP_smul (hφ k),
    fun k ↦ by simp_rw [hu_eq k]; exact (hint_u k).const_mul (|c| ^ p),
    fun k ↦ by simp_rw [hg_eq k]; exact (hint_g k).const_mul (|c| ^ p),
    by simp_rw [hu_eq, integral_const_mul]; simpa only [mul_zero] using hconv_u.const_mul (|c| ^ p),
    by simp_rw [hg_eq, integral_const_mul]; simpa only [mul_zero] using hconv_g.const_mul (|c| ^ p)⟩
private lemma HasClassMGradientApprox.add {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {P : (M → ℝ) → Prop} (hP_sm : ∀ {φ}, P φ → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ)
    (hP_add : ∀ {φ ψ}, P φ → P ψ → P (φ + ψ))
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasClassMGradientApprox p μ P u₁ g₁) (h₂ : HasClassMGradientApprox p μ P u₂ g₂) :
    HasClassMGradientApprox p μ P (u₁ + u₂) (g₁ + g₂) := by
  rcases h₁ with ⟨hu₁_lp, hg₁_lp, φ₁, hφ₁, hint_u₁, hint_g₁, hconv_u₁, hconv_g₁⟩
  rcases h₂ with ⟨hu₂_lp, hg₂_lp, φ₂, hφ₂, hint_u₂, hint_g₂, hconv_u₂, hconv_g₂⟩
  obtain ⟨hu, hg, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    tendsto_add_mgradient_pair hp hu₁_lp hu₂_lp hg₁_lp hg₂_lp
      (fun k ↦ hP_sm (hφ₁ k)) (fun k ↦ hP_sm (hφ₂ k))
      hint_u₁ hint_u₂ hint_g₁ hint_g₂ hconv_u₁ hconv_u₂ hconv_g₁ hconv_g₂
  exact ⟨hu, hg, fun k ↦ φ₁ k + φ₂ k, fun k ↦ hP_add (hφ₁ k) (hφ₂ k),
    hint_u, hint_g, hconv_u, hconv_g⟩
private lemma HasClassMGradientApprox.of_tendsto {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {P : (M → ℝ) → Prop} (hP_smooth : ∀ φ, P φ → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) μ) (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) μ)
    {useq : ℕ → M → ℝ} {gseq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hmem : ∀ k, HasClassMGradientApprox p μ P (useq k) (gseq k))
    (hint_u : ∀ k, Integrable (fun x ↦ |useq k x - u x| ^ p) μ)
    (hint_g : ∀ k, Integrable (fun x ↦ ‖gseq k x - g x‖ ^ p) μ)
    (hconv_u : Tendsto (fun k ↦ ∫ x, |useq k x - u x| ^ p ∂μ) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x, ‖gseq k x - g x‖ ^ p ∂μ) atTop (𝓝 0)) :
    HasClassMGradientApprox p μ P u g := by
  have hG_seq (k : ℕ) : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gseq k x)) μ := by
    rcases (hmem k).2.2 with ⟨φ, hφP, _, hig, _, hcg⟩
    exact aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient hp
      (fun m ↦ (hP_smooth (φ m) (hφP m)).of_le (by decide)) hig hcg
  have hex (k : ℕ) : ∃ φ : M → ℝ, P φ ∧
      Integrable (fun x ↦ |φ x - useq k x| ^ p) μ ∧
      Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x - gseq k x‖ ^ p) μ ∧
      (∫ x, |φ x - useq k x| ^ p ∂μ) < (1 / 2 : ℝ) ^ k ∧
      (∫ x, ‖mgradient (𝓡∂ (n + 1)) φ x - gseq k x‖ ^ p ∂μ) < (1 / 2 : ℝ) ^ k := by
    rcases (hmem k).2.2 with ⟨φ, hφP, hiu, hig, hcu, hcg⟩
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨m, hm₁, hm₂⟩ :=
      ((hcu.eventually (gt_mem_nhds hpos)).and (hcg.eventually (gt_mem_nhds hpos))).exists
    exact ⟨φ m, hφP m, hiu m, hig m, hm₁, hm₂⟩
  choose ψ hψP hiu_ψ hig_ψ hlt_u hlt_g using hex
  have hψ_sm (k : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ψ k) := hP_smooth (ψ k) (hψP k)
  have hu_bound (k : ℕ) (x : M) :
      |ψ k x - u x| ^ p ≤ 2 ^ p * (|ψ k x - useq k x| ^ p + |useq k x - u x| ^ p) := by
    have htri : |ψ k x - u x| ≤ |ψ k x - useq k x| + |useq k x - u x| := by
      have heq : ψ k x - u x = (ψ k x - useq k x) + (useq k x - u x) := by ring
      rw [heq]; exact abs_add_le _ _
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le)
  have hg_bound (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ^ p ≤
        2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (ψ k) x - gseq k x‖ ^ p + ‖gseq k x - g x‖ ^ p) := by
    have htri : ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ≤
        ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - gseq k x‖ + ‖gseq k x - g x‖ := by
      have heq : mgradient (𝓡∂ (n + 1)) (ψ k) x - g x =
          (mgradient (𝓡∂ (n + 1)) (ψ k) x - gseq k x) + (gseq k x - g x) := by abel
      rw [heq]; exact norm_add_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le)
  have hint_u_ψ (k : ℕ) : Integrable (fun x ↦ |ψ k x - u x| ^ p) μ := by
    have hdom := ((hiu_ψ k).add (hint_u k)).const_mul (2 ^ p)
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
    have hmeas := hcont.comp_aestronglyMeasurable
      ((hψ_sm k).continuous.aestronglyMeasurable.sub hu_lp.aestronglyMeasurable)
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hu_bound k x
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hG_g : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) μ := by
    have hex_sub (j : ℕ) : ∃ k : ℕ, ∫ x, ‖gseq k x - g x‖ ^ p ∂μ < (1 / 2 : ℝ) ^ j :=
      (hconv_g.eventually (gt_mem_nhds (by positivity))).exists
    choose sub hsub using hex_sub
    let F (j : ℕ) (x : M) := globalBorelFrame (n := n) (M := M) x (gseq (sub j) x)
    let G (x : M) := globalBorelFrame (n := n) (M := M) x (g x)
    have hnorm_eq (j : ℕ) (x : M) : ‖F j x - G x‖ ^ p = ‖gseq (sub j) x - g x‖ ^ p := by
      simp only [F, G, ← map_sub, LinearIsometryEquiv.norm_map]
    have hterm_meas (j : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖F j x - G x‖ ^ p)) μ := by
      simp_rw [hnorm_eq j]
      exact (hint_g (sub j)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlint_lt (j : ℕ) :
        ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      simp_rw [hnorm_eq j]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_g (sub j))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact ENNReal.ofReal_le_ofReal (hsub j).le
    have hsum_lt_top : ∫⁻ x, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ < ⊤ := by
      rw [lintegral_tsum hterm_meas]
      calc ∑' j, ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ
          ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
            CompleteLattice.summable.tsum_le_tsum hlint_lt CompleteLattice.summable
        _ = ∑' j : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ j := by
            congr 1; ext j; exact ENNReal.ofReal_pow (by positivity) j
        _ = (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := ENNReal.tsum_geometric _
        _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num))
    have hae_fin : ∀ᵐ x ∂μ, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ≠ ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hterm_meas) hsum_lt_top.ne |>.mono fun _ hx ↦ hx.ne
    have hae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 (G x)) := by
      filter_upwards [hae_fin] with x hx
      have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
      have hreal : Tendsto (fun j ↦ ‖F j x - G x‖ ^ p) atTop (𝓝 0) :=
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0).congr fun j ↦ by
          simp [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)]
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity))
      have h2 := hcont.tendsto.comp hreal; rw [Real.zero_rpow (by positivity)] at h2
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (h2.congr fun j ↦ ?_)
      simp only [Function.comp_apply, one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp.ne'
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ hG_seq (sub j)) hae_tendsto
  have hint_g_ψ (k : ℕ) :
      Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ^ p) μ := by
    have hdom := ((hig_ψ k).add (hint_g k)).const_mul (2 ^ p)
    have hG_ψk := aestronglyMeasurable_globalBorelFrame_mgradient ((hψ_sm k).of_le (by decide)) μ
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ^ p) μ := by
      have heq : (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ^ p) =
          fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (ψ k) x) -
            globalBorelFrame (n := n) (M := M) x (g x)‖ ^ p := by ext x; simp [← map_sub]
      rw [heq]
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖v‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
      exact hcont.comp_aestronglyMeasurable (hG_ψk.sub hG_g)
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hg_bound k x
  refine ⟨hu_lp, hg_lp, ψ, hψP, hint_u_ψ, hint_g_ψ, ?_, ?_⟩
  · have hlim : Tendsto
        (fun k ↦ 2 ^ p * ((1 / 2 : ℝ) ^ k + ∫ x, |useq k x - u x| ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using (hgeom.add hconv_u).const_mul (2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (fun k ↦ ?_)
    calc ∫ x, |ψ k x - u x| ^ p ∂μ
        ≤ ∫ x, 2 ^ p * (|ψ k x - useq k x| ^ p + |useq k x - u x| ^ p) ∂μ :=
          integral_mono (hint_u_ψ k) (((hiu_ψ k).add (hint_u k)).const_mul (2 ^ p)) (hu_bound k)
      _ = 2 ^ p * ((∫ x, |ψ k x - useq k x| ^ p ∂μ) + ∫ x, |useq k x - u x| ^ p ∂μ) := by
          rw [integral_const_mul, integral_add (hiu_ψ k) (hint_u k)]
      _ ≤ 2 ^ p * ((1 / 2 : ℝ) ^ k + ∫ x, |useq k x - u x| ^ p ∂μ) := by
          gcongr; exact (hlt_u k).le
  · have hlim : Tendsto
        (fun k ↦ 2 ^ p * ((1 / 2 : ℝ) ^ k + ∫ x, ‖gseq k x - g x‖ ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using (hgeom.add hconv_g).const_mul (2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun k ↦ ?_)
    calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - g x‖ ^ p ∂μ
        ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (ψ k) x - gseq k x‖ ^ p +
            ‖gseq k x - g x‖ ^ p) ∂μ :=
          integral_mono (hint_g_ψ k) (((hig_ψ k).add (hint_g k)).const_mul (2 ^ p)) (hg_bound k)
      _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψ k) x - gseq k x‖ ^ p ∂μ) +
            ∫ x, ‖gseq k x - g x‖ ^ p ∂μ) := by
          rw [integral_const_mul, integral_add (hig_ψ k) (hint_g k)]
      _ ≤ 2 ^ p * ((1 / 2 : ℝ) ^ k + ∫ x, ‖gseq k x - g x‖ ^ p ∂μ) := by
          gcongr; exact (hlt_g k).le
/-! #### Algebraic and Norm-Closure Properties of `MemW1pZeroRel` -/
theorem MemW1pZeroRel.zero (p : ℝ) (hp : 0 < p) (U K : Set M) :
    MemW1pZeroRel (n := n) (M := M) p U K 0 0 :=
  memW1pZeroRel_iff.mpr (HasClassMGradientApprox.zero hp (IsSmoothVanishingNear.zero K))
theorem MemW1pZeroRel.congr_ae {p : ℝ} {U K : Set M} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroRel p U K u g)
    (hu : u =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U, g x = g' x) :
    MemW1pZeroRel p U K u' g' :=
  memW1pZeroRel_iff.mpr (HasClassMGradientApprox.congr_ae (memW1pZeroRel_iff.mp h) hu hg)
theorem MemW1pZeroRel.mono_set {p : ℝ} {U₁ U₂ K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : MemW1pZeroRel p U₂ K u g) (hU : U₁ ⊆ U₂) :
    MemW1pZeroRel p U₁ K u g := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  refine memW1pZeroRel_iff.mpr
    ⟨hu_lp.mono_measure (Measure.restrict_mono hU le_rfl),
      hg_lp.mono_measure (Measure.restrict_mono hU le_rfl),
      φ, hφ, fun k ↦ (hint_u k).mono_set hU, fun k ↦ (hint_g k).mono_set hU, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_u
      (fun _ ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      (fun k ↦ setIntegral_mono_set (hint_u k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Eventually.of_forall hU))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_g
      (fun _ ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      (fun k ↦ setIntegral_mono_set (hint_g k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Eventually.of_forall hU))
theorem MemW1pZeroRel.mono_compact {p : ℝ} {U K₁ K₂ : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : MemW1pZeroRel p U K₂ u g) (hK : K₁ ⊆ K₂) :
    MemW1pZeroRel p U K₁ u g := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  exact memW1pZeroRel_iff.mpr
    ⟨hu_lp, hg_lp, φ, fun k ↦ (hφ k).mono hK, hint_u, hint_g, hconv_u, hconv_g⟩
theorem MemW1pZeroRel.smul {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ) (h : MemW1pZeroRel p U K u g) :
    MemW1pZeroRel p U K (c • u) (c • g) :=
  memW1pZeroRel_iff.mpr (HasClassMGradientApprox.smul c (fun hφ ↦ hφ.smul c)
    (memW1pZeroRel_iff.mp h))
theorem MemW1pZeroRel.neg {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroRel p U K u g) :
    MemW1pZeroRel p U K (-u) (-g) := by simpa only [neg_one_smul] using h.smul (-1)
theorem MemW1pZeroRel.add {p : ℝ} (hp : 0 < p) {U K : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroRel p U K u₁ g₁) (h₂ : MemW1pZeroRel p U K u₂ g₂) :
    MemW1pZeroRel p U K (u₁ + u₂) (g₁ + g₂) :=
  memW1pZeroRel_iff.mpr (HasClassMGradientApprox.add hp
    (fun hφ ↦ (isSmoothVanishingNear_iff.mp hφ).1) (fun hφ hψ ↦ hφ.add hψ)
    (memW1pZeroRel_iff.mp h₁) (memW1pZeroRel_iff.mp h₂))
theorem MemW1pZeroRel.sub {p : ℝ} (hp : 0 < p) {U K : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroRel p U K u₁ g₁) (h₂ : MemW1pZeroRel p U K u₂ g₂) :
    MemW1pZeroRel p U K (u₁ - u₂) (g₁ - g₂) := by simpa only [sub_eq_add_neg] using h₁.add hp h₂.neg
/-- On a domain `U` with compact closure, any `u ∈ C_0^∞(M, K)` belongs to `W̊_p^1(U, K)`. -/
theorem MemW1pZeroRel.of_isSmoothVanishingNear_of_isCompact_closure
    {p : ℝ} (hp : 0 < p) {U K : Set M} (hU : IsCompact (closure U)) {u : M → ℝ}
    (hu : IsSmoothVanishingNear (n := n) K u) :
    MemW1pZeroRel p U K u (mgradient (𝓡∂ (n + 1)) u) := by
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u := (isSmoothVanishingNear_iff.mp hu).1
  have hw := HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp hU hsm
  refine memW1pZeroRel_iff.mpr ⟨hw.memLp_u, hw.memLp_norm_g, fun _ ↦ u, fun _ ↦ hu,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩ <;> simp [Real.zero_rpow hp.ne']
/-- `W̊_p^1(U, K)` is closed under `L^p(U) × L^p(U)` convergence. -/
theorem MemW1pZeroRel.of_tendsto {p : ℝ} (hp : 0 < p) {U K : Set M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    {useq : ℕ → M → ℝ} {gseq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hmem : ∀ k, MemW1pZeroRel p U K (useq k) (gseq k))
    (hint_u : ∀ k, IntegrableOn (fun x ↦ |useq k x - u x| ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ k, IntegrableOn (fun x ↦ ‖gseq k x - g x‖ ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun k ↦ ∫ x in U, |useq k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x in U, ‖gseq k x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemW1pZeroRel p U K u g :=
  memW1pZeroRel_iff.mpr (HasClassMGradientApprox.of_tendsto hp
    (fun _ h ↦ (isSmoothVanishingNear_iff.mp h).1) hu_lp hg_lp
    (fun k ↦ memW1pZeroRel_iff.mp (hmem k)) hint_u hint_g hconv_u hconv_g)
/-! #### Algebraic and Norm-Closure Properties of `MemW1pZeroOn` and `MemW1pZeroInterior` -/
theorem MemW1pZeroOn.zero (p : ℝ) (hp : 0 < p) (Ω : Set M) :
    MemW1pZeroOn (n := n) (M := M) p Ω 0 0 :=
  memW1pZeroOn_iff.mpr (HasClassMGradientApprox.zero hp (IsSmoothCompactSupportOn.zero Ω))
theorem MemW1pZeroOn.congr_ae {p : ℝ} {Ω : Set M} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g)
    (hu : u =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M), g x = g' x) :
    MemW1pZeroOn p Ω u' g' :=
  memW1pZeroOn_iff.mpr (HasClassMGradientApprox.congr_ae (memW1pZeroOn_iff.mp h) hu hg)
theorem MemW1pZeroOn.smul {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ) (h : MemW1pZeroOn p Ω u g) :
    MemW1pZeroOn p Ω (c • u) (c • g) :=
  memW1pZeroOn_iff.mpr (HasClassMGradientApprox.smul c (fun hφ ↦ hφ.smul c)
    (memW1pZeroOn_iff.mp h))
theorem MemW1pZeroOn.neg {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) :
    MemW1pZeroOn p Ω (-u) (-g) := by simpa only [neg_one_smul] using h.smul (-1)
theorem MemW1pZeroOn.add {p : ℝ} (hp : 0 < p) {Ω : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroOn p Ω u₁ g₁) (h₂ : MemW1pZeroOn p Ω u₂ g₂) :
    MemW1pZeroOn p Ω (u₁ + u₂) (g₁ + g₂) :=
  memW1pZeroOn_iff.mpr (HasClassMGradientApprox.add hp
    (fun hφ ↦ (isSmoothCompactSupportOn_iff.mp hφ).1) (fun hφ hψ ↦ hφ.add hψ)
    (memW1pZeroOn_iff.mp h₁) (memW1pZeroOn_iff.mp h₂))
theorem MemW1pZeroOn.sub {p : ℝ} (hp : 0 < p) {Ω : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroOn p Ω u₁ g₁) (h₂ : MemW1pZeroOn p Ω u₂ g₂) :
    MemW1pZeroOn p Ω (u₁ - u₂) (g₁ - g₂) := by simpa only [sub_eq_add_neg] using h₁.add hp h₂.neg
/-- `W̊_p^1(Ω)` is closed under `L^p(M) × L^p(M)` convergence. -/
theorem MemW1pZeroOn.of_tendsto {p : ℝ} (hp : 0 < p) {Ω : Set M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    {useq : ℕ → M → ℝ} {gseq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hmem : ∀ k, MemW1pZeroOn p Ω (useq k) (gseq k))
    (hint_u : ∀ k, Integrable (fun x ↦ |useq k x - u x| ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ k, Integrable (fun x ↦ ‖gseq k x - g x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun k ↦ ∫ x, |useq k x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x, ‖gseq k x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemW1pZeroOn p Ω u g :=
  memW1pZeroOn_iff.mpr (HasClassMGradientApprox.of_tendsto hp
    (fun _ h ↦ (isSmoothCompactSupportOn_iff.mp h).1) hu_lp hg_lp
    (fun k ↦ memW1pZeroOn_iff.mp (hmem k)) hint_u hint_g hconv_u hconv_g)
theorem MemW1pZeroInterior.zero (p : ℝ) (hp : 0 < p) : MemW1pZeroInterior (n := n) (M := M) p 0 0 :=
  memW1pZeroInterior_iff.mpr (MemW1pZeroOn.zero p hp ((𝓡∂ (n + 1)).interior M))
theorem MemW1pZeroInterior.congr_ae {p : ℝ} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroInterior p u g)
    (hu : u =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M), g x = g' x) :
    MemW1pZeroInterior p u' g' :=
  memW1pZeroInterior_iff.mpr ((memW1pZeroInterior_iff.mp h).congr_ae hu hg)
theorem MemW1pZeroInterior.smul {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ) (h : MemW1pZeroInterior p u g) :
    MemW1pZeroInterior p (c • u) (c • g) :=
  memW1pZeroInterior_iff.mpr ((memW1pZeroInterior_iff.mp h).smul c)
theorem MemW1pZeroInterior.neg {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroInterior p u g) :
    MemW1pZeroInterior p (-u) (-g) :=
  memW1pZeroInterior_iff.mpr (memW1pZeroInterior_iff.mp h).neg
theorem MemW1pZeroInterior.add {p : ℝ} (hp : 0 < p) {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroInterior p u₁ g₁) (h₂ : MemW1pZeroInterior p u₂ g₂) :
    MemW1pZeroInterior p (u₁ + u₂) (g₁ + g₂) :=
  memW1pZeroInterior_iff.mpr ((memW1pZeroInterior_iff.mp h₁).add hp (memW1pZeroInterior_iff.mp h₂))
theorem MemW1pZeroInterior.sub {p : ℝ} (hp : 0 < p) {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroInterior p u₁ g₁) (h₂ : MemW1pZeroInterior p u₂ g₂) :
    MemW1pZeroInterior p (u₁ - u₂) (g₁ - g₂) :=
  memW1pZeroInterior_iff.mpr ((memW1pZeroInterior_iff.mp h₁).sub hp (memW1pZeroInterior_iff.mp h₂))
/-- Any `(u, g) ∈ W̊_p^1(M \ ∂M)` belongs to `W̊_p^1(U, K)` for every `U ⊆ M` and every subset
`K ⊆ ∂M`. -/
theorem MemW1pZeroInterior.memW1pZeroRel_of_subset_boundary {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : MemW1pZeroInterior p u g) (hK : K ⊆ (𝓡∂ (n + 1)).boundary M) :
    MemW1pZeroRel p U K u g := by
  rcases memW1pZeroOn_iff.mp (memW1pZeroInterior_iff.mp hu) with
    ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  exact memW1pZeroRel_of_global_approx hu_lp hg_lp
    (fun k ↦ IsSmoothCompactSupportInterior.isSmoothVanishingNear_of_subset_boundary
      (isSmoothCompactSupportInterior_iff.mpr (isSmoothCompactSupportOn_iff.mp (hφ k))) hK)
    hint_u hint_g hconv_u hconv_g
/-- Any `(u, g) ∈ W̊_p^1(M \ ∂M)` has zero trace on every subset `K ⊆ ∂M`. -/
theorem MemW1pZeroInterior.eqOnCompactTrace_zero {p : ℝ} {K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : MemW1pZeroInterior p u g) (hK : K ⊆ (𝓡∂ (n + 1)).boundary M) :
    EqOnCompactTrace p K u g 0 0 := by
  refine eqOnCompactTrace_iff.mpr ⟨univ, isOpen_univ, subset_univ K, ?_⟩
  simpa only [sub_zero] using hu.memW1pZeroRel_of_subset_boundary (U := univ) hK
/-! #### Equivalence Relation and Linear Structure of `EqOnCompactTrace` and `HasBoundaryTrace` -/
theorem EqOnCompactTrace.refl {p : ℝ} (hp : 0 < p) (K : Set M) (φ : M → ℝ)
    (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    EqOnCompactTrace p K φ gφ φ gφ := by
  refine eqOnCompactTrace_iff.mpr ⟨univ, isOpen_univ, subset_univ K, ?_⟩
  simpa only [sub_self] using MemW1pZeroRel.zero (n := n) (M := M) p hp univ K
theorem EqOnCompactTrace.symm {p : ℝ} {K : Set M} {φ ψ : M → ℝ}
    {gφ gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : EqOnCompactTrace p K φ gφ ψ gψ) :
    EqOnCompactTrace p K ψ gψ φ gφ := by
  rcases eqOnCompactTrace_iff.mp h with ⟨U, hUo, hKU, hrel⟩
  refine eqOnCompactTrace_iff.mpr ⟨U, hUo, hKU, ?_⟩; simpa only [neg_sub] using hrel.neg
theorem EqOnCompactTrace.trans {p : ℝ} (hp : 0 < p) {K : Set M}
    {φ₁ φ₂ φ₃ : M → ℝ} {gφ₁ gφ₂ gφ₃ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁₂ : EqOnCompactTrace p K φ₁ gφ₁ φ₂ gφ₂) (h₂₃ : EqOnCompactTrace p K φ₂ gφ₂ φ₃ gφ₃) :
    EqOnCompactTrace p K φ₁ gφ₁ φ₃ gφ₃ := by
  rcases eqOnCompactTrace_iff.mp h₁₂ with ⟨U₁, hU₁o, hKU₁, hrel₁⟩
  rcases eqOnCompactTrace_iff.mp h₂₃ with ⟨U₂, hU₂o, hKU₂, hrel₂⟩
  refine eqOnCompactTrace_iff.mpr ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, subset_inter hKU₁ hKU₂, ?_⟩
  have hsum := (hrel₁.mono_set inter_subset_left).add hp (hrel₂.mono_set inter_subset_right)
  simpa only [sub_add_sub_cancel] using hsum
theorem EqOnCompactTrace.mono {p : ℝ} {K₁ K₂ : Set M} {φ ψ : M → ℝ}
    {gφ gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : EqOnCompactTrace p K₂ φ gφ ψ gψ) (hK : K₁ ⊆ K₂) :
    EqOnCompactTrace p K₁ φ gφ ψ gψ := by
  rcases eqOnCompactTrace_iff.mp h with ⟨U, hUo, hK₂U, hrel⟩
  exact eqOnCompactTrace_iff.mpr ⟨U, hUo, hK.trans hK₂U, hrel.mono_compact hK⟩
theorem EqOnCompactTrace.smul {p : ℝ} {K : Set M} {φ ψ : M → ℝ}
    {gφ gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (h : EqOnCompactTrace p K φ gφ ψ gψ) :
    EqOnCompactTrace p K (c • φ) (c • gφ) (c • ψ) (c • gψ) := by
  rcases eqOnCompactTrace_iff.mp h with ⟨U, hUo, hKU, hrel⟩
  refine eqOnCompactTrace_iff.mpr ⟨U, hUo, hKU, ?_⟩; simpa only [smul_sub] using hrel.smul c
theorem EqOnCompactTrace.neg {p : ℝ} {K : Set M} {φ ψ : M → ℝ}
    {gφ gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : EqOnCompactTrace p K φ gφ ψ gψ) :
    EqOnCompactTrace p K (-φ) (-gφ) (-ψ) (-gψ) := by
  simpa only [neg_one_smul] using h.smul (-1)
theorem EqOnCompactTrace.add {p : ℝ} (hp : 0 < p) {K : Set M}
    {φ₁ ψ₁ φ₂ ψ₂ : M → ℝ} {gφ₁ gψ₁ gφ₂ gψ₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : EqOnCompactTrace p K φ₁ gφ₁ ψ₁ gψ₁) (h₂ : EqOnCompactTrace p K φ₂ gφ₂ ψ₂ gψ₂) :
    EqOnCompactTrace p K (φ₁ + φ₂) (gφ₁ + gφ₂) (ψ₁ + ψ₂) (gψ₁ + gψ₂) := by
  rcases eqOnCompactTrace_iff.mp h₁ with ⟨U₁, hU₁o, hKU₁, hrel₁⟩
  rcases eqOnCompactTrace_iff.mp h₂ with ⟨U₂, hU₂o, hKU₂, hrel₂⟩
  refine eqOnCompactTrace_iff.mpr ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, subset_inter hKU₁ hKU₂, ?_⟩
  have hsum := (hrel₁.mono_set inter_subset_left).add hp (hrel₂.mono_set inter_subset_right)
  simpa only [add_sub_add_comm] using hsum
theorem EqOnCompactTrace.sub {p : ℝ} (hp : 0 < p) {K : Set M}
    {φ₁ ψ₁ φ₂ ψ₂ : M → ℝ} {gφ₁ gψ₁ gφ₂ gψ₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : EqOnCompactTrace p K φ₁ gφ₁ ψ₁ gψ₁) (h₂ : EqOnCompactTrace p K φ₂ gφ₂ ψ₂ gψ₂) :
    EqOnCompactTrace p K (φ₁ - φ₂) (gφ₁ - gφ₂) (ψ₁ - ψ₂) (gψ₁ - gψ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hp h₂.neg
/-- Canonical domain lemma for `EqOnCompactTrace`: if `(φ, gφ), (ψ, gψ) ∈ W_{p, loc}^1(M)` satisfy
`φ|_K = ψ` on a compact set `K ⊆ M`, then `(φ - ψ, gφ - gψ) ∈ W̊_p^1(U, K)` on every subset
`U ⊆ M` with compact closure. -/
theorem EqOnCompactTrace.memW1pZeroRel_of_isCompact_closure
    [T2Space M] [SecondCountableTopology M] {p : ℝ} (hp : 0 < p)
    {K U : Set M} (hK : IsCompact K) (hU : IsCompact (closure U))
    {φ ψ : M → ℝ} {gφ gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hφ : HasWeakMGradientLoc p φ gφ) (hψ : HasWeakMGradientLoc p ψ gψ)
    (htr : EqOnCompactTrace p K φ gφ ψ gψ) :
    MemW1pZeroRel p U K (φ - ψ) (gφ - gψ) := by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  rcases eqOnCompactTrace_iff.mp htr with ⟨U₀, hU₀_o, hKU₀, hrel_0⟩
  set f := φ - ψ; set gf := gφ - gψ
  have hf_loc : HasWeakMGradientLoc p f gf := hφ.sub hp hψ
  obtain ⟨_, η, _, _, _, _, hη_on, _, _, _, h1_sub_η⟩ :=
    exists_isSmoothCompactSupportOn_eq_one_nhds (n := n) hK hU₀_o hKU₀
  rcases isSmoothCompactSupportOn_iff.mp hη_on with ⟨hηs, hηc, hη_supp⟩
  have hrel_Kη : MemW1pZeroRel p (tsupport η) K f gf := hrel_0.mono_set hη_supp
  rcases memW1pZeroRel_iff.mp hrel_Kη with ⟨_, _, α, hα, hint_u_α, hint_g_α, hconv_u_α, hconv_g_α⟩
  have hα_sm (k : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (α k) :=
    (isSmoothVanishingNear_iff.mp (hα k)).1
  obtain ⟨hηf_lp, hgηf_lp, hint_u_1, hint_g_1, hconv_u_1, hconv_g_1⟩ :=
    global_approx_of_tsupport_approx hp hηs hηc hrel_Kη.hasWeakMGradientOn
      hα_sm hint_u_α hint_g_α hconv_u_α hconv_g_α
  have hpart1 : MemW1pZeroRel p U K (fun x ↦ η x * f x)
      (fun x ↦ η x • gf x + f x • mgradient (𝓡∂ (n + 1)) η x) :=
    memW1pZeroRel_of_global_approx hηf_lp hgηf_lp (fun k ↦ (hα k).mul_right hηs)
      hint_u_1 hint_g_1 hconv_u_1 hconv_g_1
  obtain ⟨L, hLc, hUL, _⟩ := exists_compact_between hU isOpen_univ (subset_univ (closure U))
  have hVc : IsCompact (closure (interior L)) :=
    hLc.of_isClosed_subset isClosed_closure
      ((closure_mono interior_subset).trans hLc.isClosed.closure_eq.le)
  have hf_U : HasWeakMGradientOn p U f gf :=
    (hasWeakMGradientLoc_iff.mp hf_loc (interior L) isOpen_interior hVc).mono
      (subset_closure.trans hUL)
  rcases hasWeakMGradientOn_iff.mp hf_U with
    ⟨hf_lp, hgf_lp, β, hβ, hint_u_β, hint_g_β, hconv_u_β, hconv_g_β⟩
  have h1_η_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ 1 - η x) :=
    (isSmoothVanishingNear_iff.mp h1_sub_η).1
  obtain ⟨h2_lp, hg2_lp, hint_u_2, hint_g_2, hconv_u_2, hconv_g_2⟩ :=
    mul_contMDiff_approx_on_isCompact_closure hp hU hf_lp hgf_lp h1_η_sm hβ
      hint_u_β hint_g_β hconv_u_β hconv_g_β
  have hpart2 : MemW1pZeroRel p U K (fun x ↦ (1 - η x) * f x)
      (fun x ↦ (1 - η x) • gf x + f x • mgradient (𝓡∂ (n + 1)) (fun y ↦ 1 - η y) x) :=
    memW1pZeroRel_iff.mpr
      ⟨h2_lp, hg2_lp, fun k ↦ (fun x ↦ 1 - η x) * β k, fun k ↦ h1_sub_η.mul_left (hβ k),
        hint_u_2, hint_g_2, hconv_u_2, hconv_g_2⟩
  have hsum := hpart1.add hp hpart2
  refine hsum.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.add_apply]; ring
  · dsimp only [Pi.add_apply]
    have hmd1 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) η :=
      (hηs.of_le (by decide)).mdifferentiable one_ne_zero
    have hmd2 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (fun y : M ↦ 1 - η y) :=
      (h1_η_sm.of_le (by decide)).mdifferentiable one_ne_zero
    have hgrad_sum :
        mgradient (𝓡∂ (n + 1)) η x + mgradient (𝓡∂ (n + 1)) (fun y ↦ 1 - η y) x = 0 := by
      have h1 := congrFun (mgradient_add hmd1 hmd2) x; dsimp only [Pi.add_apply] at h1
      have hconst : (η + fun y : M ↦ 1 - η y) = fun _ : M ↦ (1 : ℝ) := by
        ext y; dsimp only [Pi.add_apply]; ring
      rw [← h1, hconst, mgradient_const]; rfl
    calc (η x • gf x + f x • mgradient (𝓡∂ (n + 1)) η x) +
          ((1 - η x) • gf x + f x • mgradient (𝓡∂ (n + 1)) (fun y ↦ 1 - η y) x)
        = (η x + (1 - η x)) • gf x +
            f x • (mgradient (𝓡∂ (n + 1)) η x +
              mgradient (𝓡∂ (n + 1)) (fun y ↦ 1 - η y) x) := by rw [add_smul, smul_add]; abel
      _ = gf x := by rw [hgrad_sum, smul_zero, add_zero, add_sub_cancel, one_smul]
theorem HasBoundaryTrace.refl {p : ℝ} (hp : 0 < p) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasBoundaryTrace p u gu u gu := by
  refine hasBoundaryTrace_iff.mpr fun ψ _ ↦ ?_
  refine (MemW1pZeroInterior.zero (n := n) (M := M) p hp).congr_ae
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.zero_apply]; ring)
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.zero_apply]; simp)
theorem HasBoundaryTrace.symm {p : ℝ} {u h : M → ℝ}
    {gu gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (htr : HasBoundaryTrace p u gu h gh) :
    HasBoundaryTrace p h gh u gu := by
  refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
  have hneg := (hasBoundaryTrace_iff.mp htr ψ hψ).neg
  refine hneg.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.neg_apply]; ring
  · dsimp only [Pi.neg_apply]; rw [neg_add, ← smul_neg, neg_sub, ← neg_smul, neg_sub]
theorem HasBoundaryTrace.trans {p : ℝ} (hp : 0 < p)
    {u₁ u₂ u₃ : M → ℝ} {gu₁ gu₂ gu₃ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁₂ : HasBoundaryTrace p u₁ gu₁ u₂ gu₂) (h₂₃ : HasBoundaryTrace p u₂ gu₂ u₃ gu₃) :
    HasBoundaryTrace p u₁ gu₁ u₃ gu₃ := by
  refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
  have hsum := (hasBoundaryTrace_iff.mp h₁₂ ψ hψ).add hp (hasBoundaryTrace_iff.mp h₂₃ ψ hψ)
  refine hsum.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.add_apply]; ring
  · dsimp only [Pi.add_apply]
    calc (ψ x • (gu₁ x - gu₂ x) + (u₁ x - u₂ x) • mgradient (𝓡∂ (n + 1)) ψ x) +
          (ψ x • (gu₂ x - gu₃ x) + (u₂ x - u₃ x) • mgradient (𝓡∂ (n + 1)) ψ x)
        = ψ x • ((gu₁ x - gu₂ x) + (gu₂ x - gu₃ x)) +
            ((u₁ x - u₂ x) + (u₂ x - u₃ x)) • mgradient (𝓡∂ (n + 1)) ψ x := by
          rw [smul_add, add_smul]; abel
      _ = ψ x • (gu₁ x - gu₃ x) + (u₁ x - u₃ x) • mgradient (𝓡∂ (n + 1)) ψ x := by
          rw [sub_add_sub_cancel, sub_add_sub_cancel]
theorem HasBoundaryTrace.smul {p : ℝ} {u h : M → ℝ}
    {gu gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (htr : HasBoundaryTrace p u gu h gh) :
    HasBoundaryTrace p (c • u) (c • gu) (c • h) (c • gh) := by
  refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
  have hsm := (hasBoundaryTrace_iff.mp htr ψ hψ).smul c
  refine hsm.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.smul_apply, smul_eq_mul]; ring
  · dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [smul_add, smul_comm c (ψ x), smul_sub, ← smul_assoc, smul_eq_mul, mul_sub]
theorem HasBoundaryTrace.neg {p : ℝ} {u h : M → ℝ}
    {gu gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (htr : HasBoundaryTrace p u gu h gh) :
    HasBoundaryTrace p (-u) (-gu) (-h) (-gh) := by simpa only [neg_one_smul] using htr.smul (-1)
theorem HasBoundaryTrace.add {p : ℝ} (hp : 0 < p)
    {u₁ h₁ u₂ h₂ : M → ℝ} {gu₁ gh₁ gu₂ gh₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (htr₁ : HasBoundaryTrace p u₁ gu₁ h₁ gh₁) (htr₂ : HasBoundaryTrace p u₂ gu₂ h₂ gh₂) :
    HasBoundaryTrace p (u₁ + u₂) (gu₁ + gu₂) (h₁ + h₂) (gh₁ + gh₂) := by
  refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
  have hsum := (hasBoundaryTrace_iff.mp htr₁ ψ hψ).add hp (hasBoundaryTrace_iff.mp htr₂ ψ hψ)
  refine hsum.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.add_apply]; ring
  · dsimp only [Pi.add_apply]
    calc (ψ x • (gu₁ x - gh₁ x) + (u₁ x - h₁ x) • mgradient (𝓡∂ (n + 1)) ψ x) +
          (ψ x • (gu₂ x - gh₂ x) + (u₂ x - h₂ x) • mgradient (𝓡∂ (n + 1)) ψ x)
        = ψ x • ((gu₁ x - gh₁ x) + (gu₂ x - gh₂ x)) +
            ((u₁ x - h₁ x) + (u₂ x - h₂ x)) • mgradient (𝓡∂ (n + 1)) ψ x := by
          rw [smul_add, add_smul]; abel
      _ = ψ x • ((gu₁ x + gu₂ x) - (gh₁ x + gh₂ x)) +
            ((u₁ x + u₂ x) - (h₁ x + h₂ x)) • mgradient (𝓡∂ (n + 1)) ψ x := by
          rw [add_sub_add_comm, add_sub_add_comm]
theorem HasBoundaryTrace.sub {p : ℝ} (hp : 0 < p)
    {u₁ h₁ u₂ h₂ : M → ℝ} {gu₁ gh₁ gu₂ gh₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (htr₁ : HasBoundaryTrace p u₁ gu₁ h₁ gh₁) (htr₂ : HasBoundaryTrace p u₂ gu₂ h₂ gh₂) :
    HasBoundaryTrace p (u₁ - u₂) (gu₁ - gu₂) (h₁ - h₂) (gh₁ - gh₂) := by
  simpa only [sub_eq_add_neg] using htr₁.add hp htr₂.neg
/-- Any `(u, gu) ∈ W̊_p^1(M \ ∂M)` has zero Dirichlet boundary trace `u|_{∂M} = 0`. -/
theorem MemW1pZeroInterior.hasBoundaryTrace_zero
    {p : ℝ} (hp : 0 < p) {u : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : MemW1pZeroInterior p u gu) :
    HasBoundaryTrace p u gu 0 0 := by
  rcases memW1pZeroOn_iff.mp (memW1pZeroInterior_iff.mp hu) with
    ⟨_, _, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
  rcases isSmoothCompactSupport_iff.mp hψ with ⟨hψs, hψc⟩
  have hu_K : HasWeakMGradientOn p (tsupport ψ) u gu :=
    (memW1pZeroInterior_iff.mp hu).hasWeakMGradientOn (tsupport ψ)
  have hφ_sm (k : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k) :=
    (isSmoothCompactSupportOn_iff.mp (hφ k)).1
  obtain ⟨hψu_lp, hgψu_lp, hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩ :=
    global_approx_of_tsupport_approx hp hψs hψc hu_K hφ_sm
      (fun k ↦ (hint_u k).integrableOn) (fun k ↦ (hint_g k).integrableOn)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_u
        (fun _ ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
        (fun k ↦ setIntegral_le_integral (hint_u k)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_g
        (fun _ ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (fun k ↦ setIntegral_le_integral (hint_g k)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)))
  have hmem : MemW1pZeroInterior p (fun x ↦ ψ x * u x)
      (fun x ↦ ψ x • gu x + u x • mgradient (𝓡∂ (n + 1)) ψ x) :=
    memW1pZeroInterior_iff.mpr <| memW1pZeroOn_iff.mpr
      ⟨hψu_lp, hgψu_lp, fun k ↦ ψ * φ k, fun k ↦ (hφ k).mul_right hψs,
        hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩
  refine hmem.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.zero_apply]; ring
  · simp

/-! ### 3. Proposition 1.1 (`\label{p1.1}`) -/
/-- Helper for Proposition 1.1: if `(f, gf) ∈ W̊_p^1(U₀, K)` and `η ∈ C_0^∞(U₀)` satisfies
`tsupport η ∩ ∂M ⊆ K`, then `(η f, η • gf + f • ∇η) ∈ W̊_p^1(M \ ∂M)`. -/
private lemma memW1pZeroInterior_mul_of_memW1pZeroRel {p : ℝ} (hp : 0 < p)
    {U₀ K : Set M} {f η : M → ℝ} {gf : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hf : MemW1pZeroRel p U₀ K f gf) (hη : IsSmoothCompactSupportOn (n := n) U₀ η)
    (hη_bd : tsupport η ∩ (𝓡∂ (n + 1)).boundary M ⊆ K) :
    MemW1pZeroInterior p (fun x ↦ η x * f x)
      (fun x ↦ η x • gf x + f x • mgradient (𝓡∂ (n + 1)) η x) := by
  rcases isSmoothCompactSupportOn_iff.mp hη with ⟨hηs, hηc, hη_supp⟩
  have hf_Kη : MemW1pZeroRel p (tsupport η) K f gf := hf.mono_set hη_supp
  rcases memW1pZeroRel_iff.mp hf_Kη with ⟨_, _, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  have hφ_sm (k : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k) :=
    (isSmoothVanishingNear_iff.mp (hφ k)).1
  obtain ⟨hηf_lp, hgηf_lp, hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩ :=
    global_approx_of_tsupport_approx hp hηs hηc hf_Kη.hasWeakMGradientOn
      hφ_sm hint_u hint_g hconv_u hconv_g
  have h_int (k : ℕ) : IsSmoothCompactSupportOn (n := n) ((𝓡∂ (n + 1)).interior M) (η * φ k) := by
    rcases isSmoothVanishingNear_iff.mp (hφ k) with ⟨hφk_s, U_k, hUk_o, hKUk, hUk_0⟩
    refine isSmoothCompactSupportOn_iff.mpr ⟨hηs.mul hφk_s, hηc.mul_right, fun x hx ↦ ?_⟩
    have hx_η : x ∈ tsupport η := tsupport_mul_subset_left hx
    have hx_φ : x ∈ tsupport (φ k) := tsupport_mul_subset_right hx
    have hx_not_Uk : x ∉ U_k := by
      intro hxU
      have hev : φ k =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hUk_o.mem_nhds hxU) fun y hy ↦ hUk_0 y hy
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hx_φ
    have hx_not_bd : x ∉ (𝓡∂ (n + 1)).boundary M :=
      fun hx_bd ↦ hx_not_Uk (hKUk (hη_bd ⟨hx_η, hx_bd⟩))
    rwa [← ModelWithCorners.compl_boundary]
  exact memW1pZeroInterior_iff.mpr <| memW1pZeroOn_iff.mpr
    ⟨hηf_lp, hgηf_lp, fun k ↦ η * φ k, h_int, hint_u_all, hint_g_all, hconv_u_all, hconv_g_all⟩
/-- **Proposition 1.1** (`\label{p1.1}`, `main.tex` lines 177–283): a function
`(u, gu) ∈ W_{p, loc}^1(M)` satisfies the boundary condition `u|_{∂M} = h` (Equation (1.2))
with `(h, gh) ∈ W_{p, loc}^1(M)` if and only if `u|_K = h` (Equation (1.4)) holds for every
compact subset `K ⊆ ∂M`. -/
theorem hasBoundaryTrace_iff_forall_isCompact_eqOnCompactTrace
    [T2Space M] [SecondCountableTopology M] {p : ℝ} (hp : 0 < p)
    {u h : M → ℝ} {gu gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientLoc p u gu) (hh : HasWeakMGradientLoc p h gh) :
    HasBoundaryTrace p u gu h gh ↔
      ∀ K : Set M, IsCompact K → K ⊆ (𝓡∂ (n + 1)).boundary M →
        EqOnCompactTrace p K u gu h gh := by
  set f := u - h; set gf := gu - gh
  have hf_loc : HasWeakMGradientLoc p f gf := hu.sub hp hh
  constructor
  · intro htr K hK hK_bd
    obtain ⟨W, ψ, hWo, _, hKW, _, hψ_on, _, hψ_nhds, hψ_cl, _⟩ :=
      exists_isSmoothCompactSupportOn_eq_one_nhds (n := n) hK isOpen_univ (subset_univ K)
    have hψ : IsSmoothCompactSupport (n := n) ψ := hψ_on.isSmoothCompactSupport
    have hmem_int := hasBoundaryTrace_iff.mp htr ψ hψ
    have hrel_W : MemW1pZeroRel p W K (fun x ↦ f x * ψ x)
        (fun x ↦ ψ x • gf x + f x • mgradient (𝓡∂ (n + 1)) ψ x) :=
      hmem_int.memW1pZeroRel_of_subset_boundary hK_bd
    refine eqOnCompactTrace_iff.mpr ⟨W, hWo, hKW, ?_⟩
    have hgrad0 : ∀ x ∈ W, mgradient (𝓡∂ (n + 1)) ψ x = 0 := by
      intro x hxW
      have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        hψ_nhds.filter_mono (nhds_le_nhdsSet (subset_closure hxW))
      rw [mgradient_eq_zero_iff, hev.mvfderiv_eq, mvfderiv_const]
    refine hrel_W.congr_ae
      ((ae_restrict_iff' hWo.measurableSet).mpr (Eventually.of_forall fun x hxW ↦ ?_))
      ((ae_restrict_iff' hWo.measurableSet).mpr (Eventually.of_forall fun x hxW ↦ ?_))
    · dsimp only [f]; rw [hψ_cl x (subset_closure hxW), mul_one]
    · dsimp only [f, gf]
      rw [hψ_cl x (subset_closure hxW), hgrad0 x hxW, one_smul, smul_zero, add_zero]
  · intro hK_all
    refine hasBoundaryTrace_iff.mpr fun ψ hψ ↦ ?_
    rcases isSmoothCompactSupport_iff.mp hψ with ⟨hψs, hψc⟩
    let K : Set M := tsupport ψ ∩ (𝓡∂ (n + 1)).boundary M
    have hbd_closed : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
      ModelWithCorners.isClosed_boundary (n := (∞ : ℕ∞ω)) (by decide)
    have hint_open : IsOpen ((𝓡∂ (n + 1)).interior M) :=
      ModelWithCorners.isOpen_interior (n := (∞ : ℕ∞ω)) (by decide)
    have hK_compact : IsCompact K := hψc.inter_right hbd_closed
    have hK_bd : K ⊆ (𝓡∂ (n + 1)).boundary M := inter_subset_right
    rcases eqOnCompactTrace_iff.mp (hK_all K hK_compact hK_bd) with ⟨U₀, hU₀_o, hKU₀, hrel_0⟩
    let K_tilde : Set M := tsupport ψ \ U₀
    have hKt_compact : IsCompact K_tilde := hψc.diff hU₀_o
    have hKt_int : K_tilde ⊆ (𝓡∂ (n + 1)).interior M := by
      intro x ⟨hx_supp, hx_not_U₀⟩; rw [← ModelWithCorners.compl_boundary]
      exact fun hx_bd ↦ hx_not_U₀ (hKU₀ ⟨hx_supp, hx_bd⟩)
    obtain ⟨_, τ, _, _, _, _, hτ_on, _, _, _, h1_sub_τ⟩ :=
      exists_isSmoothCompactSupportOn_eq_one_nhds (n := n) hKt_compact hint_open hKt_int
    rcases isSmoothCompactSupportOn_iff.mp hτ_on with ⟨hτs, _, _⟩
    rcases isSmoothVanishingNear_iff.mp h1_sub_τ with ⟨h1_τ_s, V_τ, hVτ_o, hKt_Vτ, hVτ_0⟩
    let η : M → ℝ := fun x ↦ (1 - τ x) * ψ x
    have hηs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ η := h1_τ_s.mul hψs
    have hηc : HasCompactSupport η := hψc.mul_left
    have hη_supp_ψ : tsupport η ⊆ tsupport ψ := tsupport_mul_subset_right
    have hη_supp_U₀ : tsupport η ⊆ U₀ := by
      intro x hx_η
      have hx_ψ : x ∈ tsupport ψ := hη_supp_ψ hx_η
      have hx_1_τ : x ∈ tsupport (fun y ↦ 1 - τ y) := tsupport_mul_subset_left hx_η
      have hx_not_Vτ : x ∉ V_τ := by
        intro hxV
        have hev : (fun y ↦ 1 - τ y) =ᶠ[𝓝 x] 0 :=
          eventually_of_mem (hVτ_o.mem_nhds hxV) fun y hy ↦ hVτ_0 y hy
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hx_1_τ
      by_contra hx_not_U₀; exact hx_not_Vτ (hKt_Vτ ⟨hx_ψ, hx_not_U₀⟩)
    have hη_on : IsSmoothCompactSupportOn (n := n) U₀ η :=
      isSmoothCompactSupportOn_iff.mpr ⟨hηs, hηc, hη_supp_U₀⟩
    have hη_bd : tsupport η ∩ (𝓡∂ (n + 1)).boundary M ⊆ K := inter_subset_inter_left _ hη_supp_ψ
    have hpart1 : MemW1pZeroInterior p (fun x ↦ η x * f x)
        (fun x ↦ η x • gf x + f x • mgradient (𝓡∂ (n + 1)) η x) :=
      memW1pZeroInterior_mul_of_memW1pZeroRel hp hrel_0 hη_on hη_bd
    have hτψ_int : IsSmoothCompactSupportInterior (n := n) (τ * ψ) :=
      isSmoothCompactSupportInterior_iff.mpr
        (isSmoothCompactSupportOn_iff.mp (hτ_on.mul_left hψs))
    have hpart2 : MemW1pZeroInterior p (fun x ↦ (τ * ψ) x * f x)
        (fun x ↦ (τ * ψ) x • gf x + f x • mgradient (𝓡∂ (n + 1)) (τ * ψ) x) :=
      MemW1pZeroInterior.of_hasWeakMGradientLoc_mul_left hp hf_loc hτψ_int
    have hsum := hpart1.add hp hpart2
    refine hsum.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [η, f, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
    · dsimp only [η, f, gf, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      have hmd1 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) η :=
        (hηs.of_le (by decide)).mdifferentiable one_ne_zero
      have hmd2 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (τ * ψ) :=
        ((hτs.mul hψs).of_le (by decide)).mdifferentiable one_ne_zero
      have hgrad_sum :
          mgradient (𝓡∂ (n + 1)) η x + mgradient (𝓡∂ (n + 1)) (τ * ψ) x =
            mgradient (𝓡∂ (n + 1)) ψ x := by
        have h1 := congrFun (mgradient_add hmd1 hmd2) x; dsimp only [Pi.add_apply] at h1
        have heq_ψ : η + τ * ψ = ψ := by ext y; dsimp only [η, Pi.add_apply, Pi.mul_apply]; ring
        rw [← h1, heq_ψ]
      calc (((1 - τ x) * ψ x) • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) η x) +
            ((τ x * ψ x) • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) (τ * ψ) x)
          = ((1 - τ x) * ψ x + τ x * ψ x) • (gu x - gh x) +
              (u x - h x) • (mgradient (𝓡∂ (n + 1)) η x + mgradient (𝓡∂ (n + 1)) (τ * ψ) x) := by
            rw [add_smul, smul_add]; abel
        _ = ψ x • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) ψ x := by
            have hscalar : (1 - τ x) * ψ x + τ x * ψ x = ψ x := by ring
            rw [hscalar, hgrad_sum]

/-! ### 4. Capacity Properties (a), (b), (c) (`main.tex` lines 318–343) -/
/-- For any `(u, g) ∈ W̊_p^1(Ω)`, `g` vanishes a.e. outside `Ω`, so `∫_A ‖g‖^p dV = ∫_Ω ‖g‖^p dV`
for every superset `A ⊇ Ω`. -/
theorem MemW1pZeroOn.setIntegral_norm_rpow_eq {p : ℝ} {Ω A : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) (hΩA : Ω ⊆ A) :
    ∫ x in A, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
      ∫ x in Ω, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  rcases memW1pZeroOn_iff.mp h with ⟨_, _, φ, hφ, _, hint_g, _, hconv_g⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M; set F : M → ℝ := fun x ↦ ‖g x‖ ^ p
  let S : Set M := ⋃ k : ℕ, tsupport (φ k); have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun k ↦ (isClosed_tsupport (φ k)).measurableSet
  have hS_Ω : S ⊆ Ω := iUnion_subset fun k ↦ (isSmoothCompactSupportOn_iff.mp (hφ k)).2.2
  have hF_eq_Sc (k : ℕ) {x : M} (hx : x ∈ Sᶜ) :
      ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p = F x := by
    have hx_k : x ∉ tsupport (φ k) := fun hmem ↦ hx (mem_iUnion.mpr ⟨k, hmem⟩)
    dsimp only [F]; rw [mgradient_eq_zero_of_notMem_tsupport hx_k, zero_sub, norm_neg]
  have hint_Sc : IntegrableOn F Sᶜ dV :=
    (hint_g 0).integrableOn.congr_fun (fun _ hx ↦ hF_eq_Sc 0 hx) hS_meas.compl
  have hle_Sc (k : ℕ) :
      ∫ x in Sᶜ, F x ∂dV ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂dV := by
    calc ∫ x in Sᶜ, F x ∂dV
        = ∫ x in Sᶜ, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂dV :=
          setIntegral_congr_fun hS_meas.compl fun _ hx ↦ (hF_eq_Sc k hx).symm
      _ ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂dV :=
          setIntegral_le_integral (hint_g k)
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hzero_Sc : ∫ x in Sᶜ, F x ∂dV = 0 :=
    le_antisymm (ge_of_tendsto hconv_g (Eventually.of_forall hle_Sc))
      (setIntegral_nonneg hS_meas.compl fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hae_Sc : F =ᵐ[dV.restrict Sᶜ] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_Sc).mp hzero_Sc
  have hae_ind : ∀ᵐ x ∂dV, F x = S.indicator F x := by
    filter_upwards [(ae_restrict_iff' hS_meas.compl).mp hae_Sc] with x hx
    by_cases hxS : x ∈ S
    · exact (indicator_of_mem hxS F).symm
    · rw [indicator_of_notMem hxS F]; exact hx hxS
  have heq_S {B : Set M} (hSB : S ⊆ B) : ∫ x in B, F x ∂dV = ∫ x in S, F x ∂dV := by
    rw [integral_congr_ae (ae_restrict_of_ae hae_ind), integral_indicator hS_meas,
      Measure.restrict_restrict hS_meas, inter_eq_left.mpr hSB]
  rw [heq_S (hS_Ω.trans hΩA), heq_S hS_Ω]
/-! #### Property (a): Monotonicity -/
/-- **Capacity Property (a)** (`main.tex` lines 318–326): if `K₁ ⊆ K₂` and `Ω₂ ⊆ Ω₁`, then
`cap_ψ(K₁, Ω₁) ≤ cap_ψ(K₂, Ω₂)`. -/
theorem compactRelCapacity_mono {p : ℝ} {ψ : M → ℝ} {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    {K₁ K₂ Ω₁ Ω₂ : Set M} (hK : K₁ ⊆ K₂) (hΩ : Ω₂ ⊆ Ω₁) :
    compactRelCapacity p ψ gψ K₁ Ω₁ ≤ compactRelCapacity p ψ gψ K₂ Ω₂ := by
  simp only [compactRelCapacity_def]
  refine le_iInf₂ fun φ gφ ↦ le_iInf₂ fun hφ htr ↦ ?_
  refine iInf₂_le_of_le φ gφ (iInf₂_le_of_le (hφ.mono hΩ) (htr.mono hK) ?_)
  rw [hφ.setIntegral_norm_rpow_eq hΩ]
/-- Monotonicity of `relCapacity`: if `E₁ ⊆ E₂` and `Ω₂ ⊆ Ω₁`, then
`cap_ψ(E₁, Ω₁) ≤ cap_ψ(E₂, Ω₂)`. -/
theorem relCapacity_mono {p : ℝ} {ψ : M → ℝ} {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    {E₁ E₂ Ω₁ Ω₂ : Set M} (hE : E₁ ⊆ E₂) (hΩ : Ω₂ ⊆ Ω₁) :
    relCapacity p ψ gψ E₁ Ω₁ ≤ relCapacity p ψ gψ E₂ Ω₂ := by
  simp only [relCapacity_def]; refine iSup₂_le fun K hK ↦ iSup_le fun hKE₁ ↦ ?_
  exact le_iSup₂_of_le K hK (le_iSup_of_le (hKE₁.trans hE) (compactRelCapacity_mono Subset.rfl hΩ))
/-- Monotonicity of `manifoldRelCapacity`: if `E₁ ⊆ E₂`, then `cap_ψ(E₁) ≤ cap_ψ(E₂)`. -/
theorem manifoldRelCapacity_mono {p : ℝ} {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {E₁ E₂ : Set M} (hE : E₁ ⊆ E₂) :
    manifoldRelCapacity p ψ gψ E₁ ≤ manifoldRelCapacity p ψ gψ E₂ := by
  rw [manifoldRelCapacity_def, manifoldRelCapacity_def]; exact relCapacity_mono hE Subset.rfl
/-- For any compact subset `K ⊆ E`, `cap_ψ(K, Ω) ≤ cap_ψ(E, Ω)`. -/
theorem compactRelCapacity_le_relCapacity {p : ℝ} {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {K E Ω : Set M} (hK : IsCompact K) (hKE : K ⊆ E) :
    compactRelCapacity p ψ gψ K Ω ≤ relCapacity p ψ gψ E Ω := by
  rw [relCapacity_def]; exact le_iSup₂_of_le K hK (le_iSup_of_le hKE le_rfl)
/-! #### Property (b): Homogeneity -/
/-- For `ψ = 0`, `cap_0(K, Ω) = 0`. -/
theorem compactRelCapacity_zero {p : ℝ} (hp : 0 < p) (K Ω : Set M) :
    compactRelCapacity (n := n) (M := M) p 0 0 K Ω = 0 := by
  rw [← nonpos_iff_eq_zero, compactRelCapacity_def]
  refine iInf₂_le_of_le 0 0 <|
    iInf₂_le_of_le (MemW1pZeroOn.zero p hp Ω) (EqOnCompactTrace.refl hp K 0 0) ?_
  simp [Real.zero_rpow hp.ne']
/-- For `ψ = 0`, `cap_0(E, Ω) = 0`. -/
theorem relCapacity_zero {p : ℝ} (hp : 0 < p) (E Ω : Set M) :
    relCapacity (n := n) (M := M) p 0 0 E Ω = 0 := by
  simp [relCapacity_def, compactRelCapacity_zero hp]
private lemma compactRelCapacity_smul_le {p : ℝ} (hp : 0 < p) {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (K Ω : Set M) (c : ℝ) :
    compactRelCapacity p (c • ψ) (c • gψ) K Ω ≤
      ENNReal.ofReal (|c| ^ p) * compactRelCapacity p ψ gψ K Ω := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul, compactRelCapacity_zero (n := n) (M := M) hp]
  · have hc0 : ENNReal.ofReal (|c| ^ p) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc) p)).ne'
    have h_rhs : ENNReal.ofReal (|c| ^ p) * compactRelCapacity p ψ gψ K Ω =
        ⨅ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
          (_ : MemW1pZeroOn p Ω φ gφ) (_ : EqOnCompactTrace p K φ gφ ψ gψ),
          ENNReal.ofReal (|c| ^ p) *
            ENNReal.ofReal (∫ x in Ω, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
      simp only [compactRelCapacity_def, ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    rw [h_rhs, compactRelCapacity_def]
    refine le_iInf₂ fun φ gφ ↦ le_iInf₂ fun hφ htr ↦ ?_
    refine iInf₂_le_of_le (c • φ) (c • gφ) <| iInf₂_le_of_le (hφ.smul c) (htr.smul c) ?_
    have heq :
        (∫ x in Ω, ‖(c • gφ) x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) =
          |c| ^ p * ∫ x in Ω, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
      have hpt (x : M) : ‖(c • gφ) x‖ ^ p = |c| ^ p * ‖gφ x‖ ^ p := by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
      simp_rw [hpt, integral_const_mul]
    rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) p)]
/-- **Capacity Property (b)** (`main.tex` lines 328–332) for nonzero scalar `c ≠ 0`:
`cap_{c ψ}(K, Ω) = |c|^p cap_ψ(K, Ω)`. -/
theorem compactRelCapacity_smul {p : ℝ} (hp : 0 < p) {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (K Ω : Set M) {c : ℝ} (hc : c ≠ 0) :
    compactRelCapacity p (c • ψ) (c • gψ) K Ω =
      ENNReal.ofReal (|c| ^ p) * compactRelCapacity p ψ gψ K Ω := by
  refine le_antisymm (compactRelCapacity_smul_le hp K Ω c) ?_
  have hinv := compactRelCapacity_smul_le hp (ψ := c • ψ) (gψ := c • gψ) K Ω c⁻¹
  rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at hinv
  calc ENNReal.ofReal (|c| ^ p) * compactRelCapacity p ψ gψ K Ω
      ≤ ENNReal.ofReal (|c| ^ p) *
          (ENNReal.ofReal (|c⁻¹| ^ p) * compactRelCapacity p (c • ψ) (c • gψ) K Ω) :=
        mul_le_mul_right hinv _
    _ = ENNReal.ofReal ((|c| * |c⁻¹|) ^ p) * compactRelCapacity p (c • ψ) (c • gψ) K Ω := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) p),
          ← Real.mul_rpow (abs_nonneg c) (abs_nonneg c⁻¹)]
    _ = compactRelCapacity p (c • ψ) (c • gψ) K Ω := by
        rw [← abs_mul, mul_inv_cancel₀ hc, abs_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
/-- **Capacity Property (b)** for arbitrary scalar `c : ℝ`:
`cap_{c ψ}(K, Ω) = |c|^p cap_ψ(K, Ω)`. -/
theorem compactRelCapacity_smul_all {p : ℝ} (hp : 0 < p) {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (K Ω : Set M) (c : ℝ) :
    compactRelCapacity p (c • ψ) (c • gψ) K Ω =
      ENNReal.ofReal (|c| ^ p) * compactRelCapacity p ψ gψ K Ω := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow hp.ne', compactRelCapacity_zero (n := n) (M := M) hp]
  · exact compactRelCapacity_smul hp K Ω hc
/-- Homogeneity of `relCapacity` for `c ≠ 0`: `cap_{c ψ}(E, Ω) = |c|^p cap_ψ(E, Ω)`. -/
theorem relCapacity_smul {p : ℝ} (hp : 0 < p) {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (E Ω : Set M) {c : ℝ} (hc : c ≠ 0) :
    relCapacity p (c • ψ) (c • gψ) E Ω =
      ENNReal.ofReal (|c| ^ p) * relCapacity p ψ gψ E Ω := by
  simp only [relCapacity_def, compactRelCapacity_smul hp _ _ hc, ENNReal.mul_iSup]
/-- Homogeneity of `relCapacity` for arbitrary `c : ℝ`: `cap_{c ψ}(E, Ω) = |c|^p cap_ψ(E, Ω)`. -/
theorem relCapacity_smul_all {p : ℝ} (hp : 0 < p) {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (E Ω : Set M) (c : ℝ) :
    relCapacity p (c • ψ) (c • gψ) E Ω =
      ENNReal.ofReal (|c| ^ p) * relCapacity p ψ gψ E Ω := by
  simp only [relCapacity_def, compactRelCapacity_smul_all hp _ _ c, ENNReal.mul_iSup]
/-! #### Property (c): Subadditivity -/
omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private lemma rpow_inv_iInf {α : Sort*} {p : ℝ} (hp0 : 0 < p) (f : α → ℝ≥0∞) :
    (⨅ a, f a) ^ (1 / p) = ⨅ a, (f a) ^ (1 / p) := by
  have hpinv : 0 < 1 / p := one_div_pos.mpr hp0
  refine le_antisymm (le_iInf fun a ↦ ENNReal.rpow_le_rpow (iInf_le f a) hpinv.le) ?_
  have h1 : (⨅ a, (f a) ^ (1 / p)) ^ p ≤ ⨅ a, f a := le_iInf fun a ↦ by
    calc (⨅ b, (f b) ^ (1 / p)) ^ p
        ≤ ((f a) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (iInf_le (fun b ↦ (f b) ^ (1 / p)) a) hp0.le
      _ = f a := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ⨅ a, (f a) ^ (1 / p)
      = ((⨅ a, (f a) ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (⨅ a, f a) ^ (1 / p) := ENNReal.rpow_le_rpow h1 hpinv.le
/-- **Capacity Property (c)** (`main.tex` lines 334–342): for `1 ≤ p`,
`cap_{ψ₁ + ψ₂}(K, Ω)^{1/p} ≤ cap_{ψ₁}(K, Ω)^{1/p} + cap_{ψ₂}(K, Ω)^{1/p}`. -/
theorem compactRelCapacity_add_rpow_inv_le {p : ℝ} (hp : 1 ≤ p)
    {ψ₁ ψ₂ : M → ℝ} {gψ₁ gψ₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (K Ω : Set M) :
    (compactRelCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) K Ω) ^ (1 / p) ≤
      (compactRelCapacity p ψ₁ gψ₁ K Ω) ^ (1 / p) +
        (compactRelCapacity p ψ₂ gψ₂ K Ω) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hpinv : 0 < 1 / p := one_div_pos.mpr hp0
  simp only [compactRelCapacity_def, rpow_inv_iInf hp0]
  rw [ENNReal.iInf_add]; refine le_iInf fun φ₁ ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun gφ₁ ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun hφ₁ ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun htr₁ ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun φ₂ ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun gφ₂ ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun hφ₂ ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun htr₂ ↦ ?_
  refine iInf₂_le_of_le (φ₁ + φ₂) (gφ₁ + gφ₂) <|
    iInf₂_le_of_le (hφ₁.add hp0 hφ₂) (htr₁.add hp0 htr₂) ?_
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M; set μ := dV.restrict Ω
  set f₁ : M → ℝ := fun x ↦ ‖gφ₁ x‖; set f₂ : M → ℝ := fun x ↦ ‖gφ₂ x‖
  have hf₁_lp : MemLp f₁ (ENNReal.ofReal p) μ := (hφ₁.hasWeakMGradientOn Ω).memLp_norm_g
  have hf₂_lp : MemLp f₂ (ENNReal.ofReal p) μ := (hφ₂.hasWeakMGradientOn Ω).memLp_norm_g
  have hφ₁₂ : HasWeakMGradientOn p Ω (φ₁ + φ₂) (gφ₁ + gφ₂) :=
    (hφ₁.add hp0 hφ₂).hasWeakMGradientOn Ω
  have hint₁₂ : Integrable (fun x ↦ ‖(gφ₁ + gφ₂) x‖ ^ p) μ := hφ₁₂.integrableOn_norm_rpow hp0
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1_le_q : 1 ≤ ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hp0.le]
  have heLp_eq {f : M → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_lp : MemLp f (ENNReal.ofReal p) μ) :
      (ENNReal.ofReal (∫ x, f x ^ p ∂μ)) ^ (1 / p) = eLpNorm f (ENNReal.ofReal p) μ := by
    have hint : Integrable (fun x ↦ f x ^ p) μ := by
      have h1 := hf_lp.integrable_norm_rpow hq0 hqtop; rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hf_nn x)])
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) p)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (hf_nn x), ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp0.le]
  have hint_sum : Integrable (fun x ↦ (f₁ x + f₂ x) ^ p) μ := by
    have h1 := (hf₁_lp.add hf₂_lp).integrable_norm_rpow hq0 hqtop
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hint_le : ∫ x, ‖(gφ₁ + gφ₂) x‖ ^ p ∂μ ≤ ∫ x, (f₁ x + f₂ x) ^ p ∂μ :=
    integral_mono hint₁₂ hint_sum fun x ↦
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (gφ₁ x) (gφ₂ x)) hp0.le
  calc (ENNReal.ofReal (∫ x, ‖(gφ₁ + gφ₂) x‖ ^ p ∂μ)) ^ (1 / p)
      ≤ (ENNReal.ofReal (∫ x, (f₁ x + f₂ x) ^ p ∂μ)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) hpinv.le
    _ = eLpNorm (f₁ + f₂) (ENNReal.ofReal p) μ :=
        heLp_eq (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (hf₁_lp.add hf₂_lp)
    _ ≤ eLpNorm f₁ (ENNReal.ofReal p) μ + eLpNorm f₂ (ENNReal.ofReal p) μ := eLpNorm_add_le h1_le_q
    _ = (ENNReal.ofReal (∫ x, f₁ x ^ p ∂μ)) ^ (1 / p) +
          (ENNReal.ofReal (∫ x, f₂ x ^ p ∂μ)) ^ (1 / p) := by
        rw [heLp_eq (fun _ ↦ norm_nonneg _) hf₁_lp, heLp_eq (fun _ ↦ norm_nonneg _) hf₂_lp]
/-- Subadditivity of `relCapacity` (`1/p`-power): for `1 ≤ p`,
`cap_{ψ₁ + ψ₂}(E, Ω)^{1/p} ≤ cap_{ψ₁}(E, Ω)^{1/p} + cap_{ψ₂}(E, Ω)^{1/p}`. -/
theorem relCapacity_add_rpow_inv_le {p : ℝ} (hp : 1 ≤ p)
    {ψ₁ ψ₂ : M → ℝ} {gψ₁ gψ₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (E Ω : Set M) :
    (relCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) E Ω) ^ (1 / p) ≤
      (relCapacity p ψ₁ gψ₁ E Ω) ^ (1 / p) +
        (relCapacity p ψ₂ gψ₂ E Ω) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hpinv : 0 < 1 / p := one_div_pos.mpr hp0
  set rhs := (relCapacity p ψ₁ gψ₁ E Ω) ^ (1 / p) + (relCapacity p ψ₂ gψ₂ E Ω) ^ (1 / p)
  have hle : relCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) E Ω ≤ rhs ^ p := by
    rw [relCapacity_def]; refine iSup₂_le fun K hK ↦ iSup_le fun hKE ↦ ?_
    have hK_le : (compactRelCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) K Ω) ^ (1 / p) ≤ rhs :=
      (compactRelCapacity_add_rpow_inv_le hp K Ω).trans
        (add_le_add
          (ENNReal.rpow_le_rpow (compactRelCapacity_le_relCapacity hK hKE) hpinv.le)
          (ENNReal.rpow_le_rpow (compactRelCapacity_le_relCapacity hK hKE) hpinv.le))
    calc compactRelCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) K Ω
        = ((compactRelCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) K Ω) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ rhs ^ p := ENNReal.rpow_le_rpow hK_le hp0.le
  calc (relCapacity p (ψ₁ + ψ₂) (gψ₁ + gψ₂) E Ω) ^ (1 / p)
      ≤ (rhs ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hle hpinv.le
    _ = rhs := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end SobolevAndCapacity

end Papers.arxiv_2302_13366
