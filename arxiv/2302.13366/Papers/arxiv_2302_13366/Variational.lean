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

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variational Principles, Mazur Convex Combinations, and Local-to-Global Sobolev Completeness

This module formalizes the functional-analytic and variational machinery used in the proof of
Theorem 2.1 of S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions of the Dirichlet
problem for `p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`):

1. **Finite convex combinations and Mazur's theorem for gradients** (`main.tex:446–499,
   964–1008, 1097–1098`): closure of the smooth and Sobolev function classes under finite linear
   and convex combinations, convexity inequalities for the `p`-Dirichlet integral, and extraction
   of a weakly convergent gradient subsequence together with Mazur convex combinations converging
   strongly in `L^p(M)`.
2. **Norm-closedness and local-to-global completeness of `W_{p, loc}^1(M)`** (`main.tex:519–535,
   865–879, 1046–1068, 1098–1122`): diagonal closure of `HasWeakMGradientOn`, `MemW1pZeroRel`, and
   `MemW1pZeroOn` under `L^p` convergence, and gluing of a sequence that is `L^p(Ω_i)`-Cauchy on an
   open exhaustion `⋃_i Ω_i = M` with globally `L^p(M)`-convergent gradients into a global limit in
   `W_{p, loc}^1(M)`.
3. **Variational principle for the `p`-Dirichlet integral** (`main.tex:549, 879, 1123`): first
   variation of `t ↦ ∫_M ‖g + t • ∇φ‖^p dV` via the subgradient inequality for `pLaplaceVec` and
   Lebesgue dominated convergence, yielding both the Neumann (`C_0^∞(M)`) and interior
   (`C_0^∞(M \ ∂M)`) Euler–Lagrange equations.

## Main declarations

* `Papers.«arxiv-2302.13366».convex_comb_dirichlet_sub_le`,
  `Papers.«arxiv-2302.13366».convex_comb_dirichlet_le`: convexity of the `p`-Dirichlet energy under
  finite convex combinations.
* `Papers.«arxiv-2302.13366».exists_mazur_convex_combination_gradient_tendsto`: weak sequential
  compactness of `L^p(M)` (`1 < p`) and Mazur's convex combination theorem for gradients.
* `Papers.«arxiv-2302.13366».HasWeakMGradientOn.of_tendsto`: diagonal `L^p` closure of the Sobolev
  space `W_p^1(U)`.
* `Papers.«arxiv-2302.13366».exists_hasWeakMGradientLoc_of_cauchy_on_exhaustion`: local-to-global
  completeness of `W_{p, loc}^1(M)` along an open exhaustion `⋃_i Ω_i = M`.
* `Papers.«arxiv-2302.13366».memNeumannHarmonicSpace_of_isMin_dirichlet`,
  `Papers.«arxiv-2302.13366».isWeakPLaplaceHarmonicInterior_of_isMin_dirichlet`: Neumann and
  interior variational principles for minimizers of the `p`-Dirichlet integral.
-/

public section

noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

/-! ### 1. Finite Linear and Convex Combinations in Smooth and Sobolev Classes -/

section ConvexCombinations

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

theorem contMDiff_finset_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    {k : ℕ∞ω} (hu : ∀ i ∈ S, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k (u i)) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k (∑ i ∈ S, w i • u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact contMDiff_const (c := (0 : ℝ))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hj_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k (w j • u j) := by
      change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k ((fun _ : M ↦ w j) * u j)
      exact contMDiff_const.mul (hu j (Finset.mem_insert_self j s))
    exact hj_sm.add (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

theorem IsSmoothCompactSupport.finset_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (u : ι → M → ℝ) (hu : ∀ i ∈ S, IsSmoothCompactSupport (n := n) (u i)) :
    IsSmoothCompactSupport (n := n) (∑ i ∈ S, w i • u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothCompactSupport.zero (n := n) (M := M)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hu j (Finset.mem_insert_self j s)).smul (w j)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

theorem IsSmoothCompactSupportOn.finset_sum_smul {ι : Type*} {Ω : Set M} (S : Finset ι)
    (w : ι → ℝ) (u : ι → M → ℝ) (hu : ∀ i ∈ S, IsSmoothCompactSupportOn (n := n) Ω (u i)) :
    IsSmoothCompactSupportOn (n := n) Ω (∑ i ∈ S, w i • u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothCompactSupportOn.zero (n := n) Ω
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hu j (Finset.mem_insert_self j s)).smul (w j)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

theorem IsSmoothCompactSupportInterior.finset_sum_smul {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → M → ℝ)
    (hu : ∀ i ∈ S, IsSmoothCompactSupportInterior (n := n) (u i)) :
    IsSmoothCompactSupportInterior (n := n) (∑ i ∈ S, w i • u i) := by
  rw [isSmoothCompactSupportInterior_iff, ← isSmoothCompactSupportOn_iff]
  exact IsSmoothCompactSupportOn.finset_sum_smul S w u fun i hi ↦
    (hu i hi).isSmoothCompactSupportOn

theorem IsSmoothVanishingNear.finset_sum_smul {ι : Type*} {K : Set M} (S : Finset ι)
    (w : ι → ℝ) (u : ι → M → ℝ) (hu : ∀ i ∈ S, IsSmoothVanishingNear (n := n) K (u i)) :
    IsSmoothVanishingNear (n := n) K (∑ i ∈ S, w i • u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothVanishingNear.zero (n := n) K
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hu j (Finset.mem_insert_self j s)).smul (w j)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

variable [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

theorem mgradient_finset_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (hu : ∀ i ∈ S, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (u i)) :
    mgradient (𝓡∂ (n + 1)) (∑ i ∈ S, w i • u i) =
      ∑ i ∈ S, w i • mgradient (𝓡∂ (n + 1)) (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext x
    simp [mgradient_zero_apply]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hj1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (w j • u j) := by
      change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 ((fun _ : M ↦ w j) * u j)
      exact contMDiff_const.mul (hu j (Finset.mem_insert_self j s))
    have hs1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (∑ i ∈ s, w i • u i) :=
      contMDiff_finset_sum_smul s w u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [mgradient_add (hj1.mdifferentiable one_ne_zero) (hs1.mdifferentiable one_ne_zero),
      mgradient_smul, ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- Pointwise convexity of `v ↦ ‖gu - v‖ ^ p` (`1 ≤ p`) under a finite convex combination. -/
theorem norm_sub_finset_sum_smul_rpow_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (S : Finset ι) (w : ι → ℝ) (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (x : M) :
    ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p ≤ ∑ i ∈ S, w i * ‖gu x - g i x‖ ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hsub : gu x - (∑ i ∈ S, w i • g i) x = ∑ i ∈ S, w i • (gu x - g i x) := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  have htri : ‖gu x - (∑ i ∈ S, w i • g i) x‖ ≤ ∑ i ∈ S, w i * ‖gu x - g i x‖ := by
    rw [hsub]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw_nn i hi)]
  have hconv : (∑ i ∈ S, w i * ‖gu x - g i x‖) ^ p ≤ ∑ i ∈ S, w i * ‖gu x - g i x‖ ^ p := by
    simpa only [smul_eq_mul] using
      (convexOn_rpow hp).map_sum_le hw_nn hw_sum fun i _ ↦ norm_nonneg (gu x - g i x)
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0).trans hconv

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private theorem MemW1pZeroRel.zero (p : ℝ) (hp : 0 < p) (U K : Set M) :
    MemW1pZeroRel (n := n) (M := M) p U K 0 0 := by
  have hzero_g : MemLp (fun x : M ↦ ‖(0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) x‖)
      (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) :=
    (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U)).ae_eq
      (Eventually.of_forall fun _ ↦ norm_zero.symm)
  refine memW1pZeroRel_iff.mpr ⟨MemLp.zero, hzero_g, fun _ ↦ 0,
    fun _ ↦ IsSmoothVanishingNear.zero (n := n) K,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']

private theorem MemW1pZeroRel.mono_set {p : ℝ} {U₁ U₂ K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : MemW1pZeroRel p U₂ K u g) (hU : U₁ ⊆ U₂) :
    MemW1pZeroRel p U₁ K u g := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  refine memW1pZeroRel_iff.mpr
    ⟨hu_lp.mono_measure (Measure.restrict_mono hU le_rfl),
      hg_lp.mono_measure (Measure.restrict_mono hU le_rfl),
      φ, hφ, fun k ↦ (hint_u k).mono_set hU, fun k ↦ (hint_g k).mono_set hU, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_u
      (fun k ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      (fun k ↦ setIntegral_mono_set (hint_u k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Eventually.of_forall hU))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_g
      (fun k ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      (fun k ↦ setIntegral_mono_set (hint_g k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Eventually.of_forall hU))

private theorem MemW1pZeroRel.mono_compact {p : ℝ} {U K₁ K₂ : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : MemW1pZeroRel p U K₂ u g) (hK : K₁ ⊆ K₂) :
    MemW1pZeroRel p U K₁ u g := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  exact memW1pZeroRel_iff.mpr
    ⟨hu_lp, hg_lp, φ, fun k ↦ (hφ k).mono hK, hint_u, hint_g, hconv_u, hconv_g⟩

private theorem MemW1pZeroRel.smul {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (h : MemW1pZeroRel p U K u g) :
    MemW1pZeroRel p U K (c • u) (c • g) := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hgnorm_lp : MemLp (fun x ↦ ‖(c • g) x‖) (ENNReal.ofReal p) (dV.restrict U) :=
    (hg_lp.const_mul |c|).ae_eq (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hu_eq (k : ℕ) (x : M) :
      |(c • φ k) x - (c • u) x| ^ p = |c| ^ p * |φ k x - u x| ^ p := by
    change |c * φ k x - c * u x| ^ p = |c| ^ p * |φ k x - u x| ^ p
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hg_eq (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (c • φ k) x - (c • g) x‖ ^ p =
        |c| ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p := by
    rw [mgradient_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  refine memW1pZeroRel_iff.mpr
    ⟨hu_lp.const_smul c, hgnorm_lp, fun k ↦ c • φ k, fun k ↦ (hφ k).smul c,
      fun k ↦ by simp_rw [hu_eq k]; exact (hint_u k).const_mul (|c| ^ p),
      fun k ↦ by simp_rw [hg_eq k]; exact (hint_g k).const_mul (|c| ^ p),
      ?_, ?_⟩
  · simp_rw [hu_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_u.const_mul (|c| ^ p)
  · simp_rw [hg_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_g.const_mul (|c| ^ p)

private theorem MemW1pZeroOn.zero (p : ℝ) (hp : 0 < p) (Ω : Set M) :
    MemW1pZeroOn (n := n) (M := M) p Ω 0 0 := by
  have hzero_g : MemLp (fun x : M ↦ ‖(0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) x‖)
      (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)).ae_eq
      (Eventually.of_forall fun _ ↦ norm_zero.symm)
  refine memW1pZeroOn_iff.mpr ⟨MemLp.zero, hzero_g, fun _ ↦ 0,
    fun _ ↦ IsSmoothCompactSupportOn.zero (n := n) Ω,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']

private theorem MemW1pZeroOn.smul {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (h : MemW1pZeroOn p Ω u g) :
    MemW1pZeroOn p Ω (c • u) (c • g) := by
  rcases memW1pZeroOn_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hgnorm_lp : MemLp (fun x ↦ ‖(c • g) x‖) (ENNReal.ofReal p) dV :=
    (hg_lp.const_mul |c|).ae_eq (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hu_eq (k : ℕ) (x : M) :
      |(c • φ k) x - (c • u) x| ^ p = |c| ^ p * |φ k x - u x| ^ p := by
    change |c * φ k x - c * u x| ^ p = |c| ^ p * |φ k x - u x| ^ p
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hg_eq (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (c • φ k) x - (c • g) x‖ ^ p =
        |c| ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p := by
    rw [mgradient_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  refine memW1pZeroOn_iff.mpr
    ⟨hu_lp.const_smul c, hgnorm_lp, fun k ↦ c • φ k, fun k ↦ (hφ k).smul c,
      fun k ↦ by simp_rw [hu_eq k]; exact (hint_u k).const_mul (|c| ^ p),
      fun k ↦ by simp_rw [hg_eq k]; exact (hint_g k).const_mul (|c| ^ p),
      ?_, ?_⟩
  · simp_rw [hu_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_u.const_mul (|c| ^ p)
  · simp_rw [hg_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_g.const_mul (|c| ^ p)

theorem EqOnCompactTrace.mono_compact {p : ℝ} {K₁ K₂ : Set M} {φ : M → ℝ}
    {gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : EqOnCompactTrace p K₂ φ gφ ψ gψ) (hK : K₁ ⊆ K₂) :
    EqOnCompactTrace p K₁ φ gφ ψ gψ := by
  rcases eqOnCompactTrace_iff.mp h with ⟨U, hUo, hK₂U, hrel⟩
  exact eqOnCompactTrace_iff.mpr ⟨U, hUo, hK.trans hK₂U, hrel.mono_compact hK⟩

theorem HasWeakMGradientOn.finset_sum_smul {ι : Type*} {p : ℝ} (hp : 0 < p) {U : Set M}
    (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (h : ∀ i ∈ S, HasWeakMGradientOn p U (u i) (g i)) :
    HasWeakMGradientOn p U (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasWeakMGradientOn.zero (n := n) (M := M) p hp U
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (Finset.mem_insert_self j s)).smul (w j)).add hp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem HasWeakMGradientLoc.finset_sum_smul {ι : Type*} {p : ℝ} (hp : 0 < p)
    (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (h : ∀ i ∈ S, HasWeakMGradientLoc p (u i) (g i)) :
    HasWeakMGradientLoc p (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasWeakMGradientLoc.zero (n := n) (M := M) p hp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (Finset.mem_insert_self j s)).smul (w j)).add hp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem MemW1pZeroRel.add {p : ℝ} (hp : 0 < p) {U K : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroRel p U K u₁ g₁) (h₂ : MemW1pZeroRel p U K u₂ g₂) :
    MemW1pZeroRel p U K (u₁ + u₂) (g₁ + g₂) := by
  rcases memW1pZeroRel_iff.mp h₁ with
    ⟨hu₁_lp, hg₁_lp, φ₁, hφ₁, hint_u₁, hint_g₁, hconv_u₁, hconv_g₁⟩
  rcases memW1pZeroRel_iff.mp h₂ with
    ⟨hu₂_lp, hg₂_lp, φ₂, hφ₂, hint_u₂, hint_g₂, hconv_u₂, hconv_g₂⟩
  obtain ⟨hu, hg, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    tendsto_add_mgradient_pair hp hu₁_lp hu₂_lp hg₁_lp hg₂_lp
      (fun k ↦ (isSmoothVanishingNear_iff.mp (hφ₁ k)).1)
      (fun k ↦ (isSmoothVanishingNear_iff.mp (hφ₂ k)).1)
      hint_u₁ hint_u₂ hint_g₁ hint_g₂ hconv_u₁ hconv_u₂ hconv_g₁ hconv_g₂
  exact memW1pZeroRel_iff.mpr
    ⟨hu, hg, fun k ↦ φ₁ k + φ₂ k, fun k ↦ (hφ₁ k).add (hφ₂ k), hint_u, hint_g, hconv_u, hconv_g⟩

theorem MemW1pZeroRel.finset_sum_smul {ι : Type*} {p : ℝ} (hp : 0 < p) {U K : Set M}
    (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (h : ∀ i ∈ S, MemW1pZeroRel p U K (u i) (g i)) :
    MemW1pZeroRel p U K (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using MemW1pZeroRel.zero (n := n) (M := M) p hp U K
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (Finset.mem_insert_self j s)).smul (w j)).add hp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem MemW1pZeroOn.add {p : ℝ} (hp : 0 < p) {Ω : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : MemW1pZeroOn p Ω u₁ g₁) (h₂ : MemW1pZeroOn p Ω u₂ g₂) :
    MemW1pZeroOn p Ω (u₁ + u₂) (g₁ + g₂) := by
  rcases memW1pZeroOn_iff.mp h₁ with
    ⟨hu₁_lp, hg₁_lp, φ₁, hφ₁, hint_u₁, hint_g₁, hconv_u₁, hconv_g₁⟩
  rcases memW1pZeroOn_iff.mp h₂ with
    ⟨hu₂_lp, hg₂_lp, φ₂, hφ₂, hint_u₂, hint_g₂, hconv_u₂, hconv_g₂⟩
  obtain ⟨hu, hg, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    tendsto_add_mgradient_pair hp hu₁_lp hu₂_lp hg₁_lp hg₂_lp
      (fun k ↦ (isSmoothCompactSupportOn_iff.mp (hφ₁ k)).1)
      (fun k ↦ (isSmoothCompactSupportOn_iff.mp (hφ₂ k)).1)
      hint_u₁ hint_u₂ hint_g₁ hint_g₂ hconv_u₁ hconv_u₂ hconv_g₁ hconv_g₂
  exact memW1pZeroOn_iff.mpr
    ⟨hu, hg, fun k ↦ φ₁ k + φ₂ k, fun k ↦ (hφ₁ k).add (hφ₂ k), hint_u, hint_g, hconv_u, hconv_g⟩

theorem MemW1pZeroOn.finset_sum_smul {ι : Type*} {p : ℝ} (hp : 0 < p) {Ω : Set M}
    (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (h : ∀ i ∈ S, MemW1pZeroOn p Ω (u i) (g i)) :
    MemW1pZeroOn p Ω (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using MemW1pZeroOn.zero (n := n) (M := M) p hp Ω
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (Finset.mem_insert_self j s)).smul (w j)).add hp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem MemW1pZeroInterior.finset_sum_smul {ι : Type*} {p : ℝ} (hp : 0 < p)
    (S : Finset ι) (w : ι → ℝ) (u : ι → M → ℝ)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (h : ∀ i ∈ S, MemW1pZeroInterior p (u i) (g i)) :
    MemW1pZeroInterior p (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) := by
  rw [memW1pZeroInterior_iff]
  exact MemW1pZeroOn.finset_sum_smul hp S w u g fun i hi ↦
    memW1pZeroInterior_iff.mp (h i hi)

theorem EqOnCompactTrace.convex_combination {ι : Type*} {p : ℝ} (hp : 0 < p) {K : Set M}
    (S : Finset ι) (w : ι → ℝ) (hw_sum : ∑ i ∈ S, w i = 1)
    (u : ι → M → ℝ) (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    {ψ : M → ℝ} {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (htr : ∀ i ∈ S, EqOnCompactTrace p K (u i) (g i) ψ gψ) :
    EqOnCompactTrace p K (∑ i ∈ S, w i • u i) (∑ i ∈ S, w i • g i) ψ gψ := by
  classical
  have hex : ∀ i : S, ∃ U : Set M,
      IsOpen U ∧ K ⊆ U ∧ MemW1pZeroRel p U K (u i.1 - ψ) (g i.1 - gψ) :=
    fun i ↦ eqOnCompactTrace_iff.mp (htr i.1 i.2)
  choose U hUo hKU hUrel using hex
  let V : Set M := ⋂ i : S, U i
  have hVo : IsOpen V := isOpen_iInter_of_finite hUo
  have hKV : K ⊆ V := subset_iInter hKU
  have hV_sub (i : ι) (hi : i ∈ S) : V ⊆ U ⟨i, hi⟩ := iInter_subset U ⟨i, hi⟩
  have hsum_rel : MemW1pZeroRel p V K
      (∑ i ∈ S, w i • (u i - ψ)) (∑ i ∈ S, w i • (g i - gψ)) :=
    MemW1pZeroRel.finset_sum_smul hp S w (fun i ↦ u i - ψ) (fun i ↦ g i - gψ)
      fun i hi ↦ (hUrel ⟨i, hi⟩).mono_set (hV_sub i hi)
  have hu_eq : (∑ i ∈ S, w i • (u i - ψ)) = (∑ i ∈ S, w i • u i) - ψ := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  have hg_eq : (∑ i ∈ S, w i • (g i - gψ)) = (∑ i ∈ S, w i • g i) - gψ := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  rw [hu_eq, hg_eq] at hsum_rel
  exact eqOnCompactTrace_iff.mpr ⟨V, hVo, hKV, hsum_rel⟩

omit [TopologicalSpace M] [BorelSpace M] [LindelofSpace M] in
private lemma integrable_finset_sum_fun {ι : Type*} {μ : Measure M} (S : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [TopologicalSpace M] [BorelSpace M] [LindelofSpace M] in
private lemma integral_finset_sum_fun {ι : Type*} {μ : Measure M} (S : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_finset_sum_fun s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integral convexity inequality for the `p`-Dirichlet energy of `gu - ∑_{i ∈ S} w_i g_i`. -/
theorem convex_comb_dirichlet_sub_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure M} (S : Finset ι) (w : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (hmeas : ∀ i ∈ S, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gu x - g i x)) μ)
    (hint : ∀ i ∈ S, Integrable (fun x ↦ ‖gu x - g i x‖ ^ p) μ) :
    Integrable (fun x ↦ ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p) μ ∧
      ∫ x, ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p ∂μ ≤
        ∑ i ∈ S, w i * ∫ x, ‖gu x - g i x‖ ^ p ∂μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hdom : Integrable (fun x ↦ ∑ i ∈ S, w i * ‖gu x - g i x‖ ^ p) μ :=
    integrable_finset_sum_fun S (fun i x ↦ w i * ‖gu x - g i x‖ ^ p)
      fun i hi ↦ (hint i hi).const_mul (w i)
  have hsum_meas : AEStronglyMeasurable
      (fun x ↦ ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p) μ := by
    have heq : (fun x ↦ ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p) =
        fun x ↦ ‖∑ i ∈ S, w i • globalBorelFrame (n := n) (M := M) x (gu x - g i x)‖ ^ p := by
      ext x
      have hsub : gu x - (∑ i ∈ S, w i • g i) x = ∑ i ∈ S, w i • (gu x - g i x) := by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
          one_smul]
      rw [hsub, ← LinearIsometryEquiv.norm_map (globalBorelFrame (n := n) (M := M) x), map_sum]
      simp only [map_smul]
    rw [heq]
    have h1 : AEStronglyMeasurable
        (fun x ↦ ∑ i ∈ S, w i • globalBorelFrame (n := n) (M := M) x (gu x - g i x)) μ :=
      Finset.aestronglyMeasurable_fun_sum S fun i hi ↦ (hmeas i hi).const_smul (w i)
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hp0
    exact hcont.comp_aestronglyMeasurable h1
  have hint_comb : Integrable (fun x ↦ ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p) μ := by
    refine hdom.mono' hsum_meas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact norm_sub_finset_sum_smul_rpow_le hp S w hw_nn hw_sum gu g x
  refine ⟨hint_comb, ?_⟩
  calc ∫ x, ‖gu x - (∑ i ∈ S, w i • g i) x‖ ^ p ∂μ
      ≤ ∫ x, (∑ i ∈ S, w i * ‖gu x - g i x‖ ^ p) ∂μ :=
        integral_mono hint_comb hdom (norm_sub_finset_sum_smul_rpow_le hp S w hw_nn hw_sum gu g)
    _ = ∑ i ∈ S, w i * ∫ x, ‖gu x - g i x‖ ^ p ∂μ := by
        rw [integral_finset_sum_fun S (fun i x ↦ w i * ‖gu x - g i x‖ ^ p)
          fun i hi ↦ (hint i hi).const_mul (w i)]
        refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _

/-- Integral convexity inequality for the `p`-Dirichlet energy of `∑_{i ∈ S} w_i g_i`. -/
theorem convex_comb_dirichlet_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure M} (S : Finset ι) (w : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (g : ι → (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (hmeas : ∀ i ∈ S, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g i x)) μ)
    (hint : ∀ i ∈ S, Integrable (fun x ↦ ‖g i x‖ ^ p) μ) :
    Integrable (fun x ↦ ‖(∑ i ∈ S, w i • g i) x‖ ^ p) μ ∧
      ∫ x, ‖(∑ i ∈ S, w i • g i) x‖ ^ p ∂μ ≤
        ∑ i ∈ S, w i * ∫ x, ‖g i x‖ ^ p ∂μ := by
  let g0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := 0
  have h := convex_comb_dirichlet_sub_le (n := n) (M := M) hp (μ := μ) S w hw_nn hw_sum g0 g
    (fun i hi ↦ by
      have h1 : (fun x ↦ globalBorelFrame (n := n) (M := M) x (g0 x - g i x)) =
          fun x ↦ -globalBorelFrame (n := n) (M := M) x (g i x) := by
        ext x; simp [g0]
      rw [h1]; exact (hmeas i hi).neg)
    (fun i hi ↦ by simpa [g0] using hint i hi)
  simpa [g0] using h

end ConvexCombinations

/-! ### 2. Weak Sequential Compactness and Mazur's Theorem for Gradients -/

section MazurGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma coeFn_finset_sum_smul_toLp {p : ℝ} {μ : Measure M}
    {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hF_lp : ∀ i, MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x))
      (ENNReal.ofReal p) μ)
    (S : Finset ℕ) (w : ℕ → ℝ) :
    (↑(∑ i ∈ S, w i • (hF_lp i).toLp
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x))) : M → ModelE n) =ᵐ[μ]
      fun x ↦ globalBorelFrame (n := n) (M := M) x ((∑ i ∈ S, w i • gSeq i) x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (ModelE n) (ENNReal.ofReal p) μ] with x hx
    rw [Finset.sum_empty, hx]
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add
        (w j • (hF_lp j).toLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq j x)))
        (∑ i ∈ s, w i • (hF_lp i).toLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x))),
      Lp.coeFn_smul (w j)
        ((hF_lp j).toLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq j x))),
      (hF_lp j).coeFn_toLp, ih] with x hadd hsm hj_ae hs_ae
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hj_ae, hs_ae, Finset.sum_insert hj]
    simp [map_add, map_smul]

/-- Given any sequence of pairs `(u_i, g_i)` whose gradients `g_i` are `globalBorelFrame`-measurable
and uniformly bounded in `L^p(M)` (`1 < p`), weak sequential compactness of `L^p` and Mazur's
theorem yield a vector field `r` with bounded Dirichlet integral and, for each `m : ℕ`, a finite
convex combination `(r_m, gr_m)` of `{(u_i, g_i) | i ≥ m}` such that
`∫_M ‖gr_m - r‖^p dV → 0` as `m → ∞`. -/
theorem exists_mazur_convex_combination_gradient_tendsto {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hmeas : ∀ i, AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hlp : ∀ i, MemLp (fun x ↦ ‖gSeq i x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    {C : ℝ}
    (hbdd : ∀ i, ∫ x, ‖gSeq i x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤ C) :
    ∃ (r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
      (rSeq : ℕ → M → ℝ) (grSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasBoundedDirichletIntegral p r ∧
      AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
      (∀ m, ∃ (S : Finset ℕ) (w : ℕ → ℝ),
        S.Nonempty ∧ (∀ i ∈ S, m ≤ i) ∧ (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧
        rSeq m = (∑ i ∈ S, w i • uSeq i) ∧
        grSeq m = (∑ i ∈ S, w i • gSeq i)) ∧
      (∀ m, Integrable (fun x ↦ ‖grSeq m x - r x‖ ^ p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun m ↦ ∫ x, ‖grSeq m x - r x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  classical
  let _ := TauCeti.Manifold.fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE1 : (1 : ℝ≥0∞) < pE := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hF_lp (i : ℕ) : MemLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x)) pE dV := by
    refine (hlp i).of_le (hmeas i) (Eventually.of_forall fun x ↦ ?_)
    rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
  let F_lp (i : ℕ) : Lp (ModelE n) pE dV :=
    (hF_lp i).toLp (fun x ↦ globalBorelFrame (n := n) (M := M) x (gSeq i x))
  have hF_pow (i : ℕ) : ‖F_lp i‖ ^ p = ∫ x, ‖gSeq i x‖ ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (F_lp i)
    simp only [pE, ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [(hF_lp i).coeFn_toLp] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  set R : ℝ := (max C 0) ^ (1 / p)
  have hbdd_F (i : ℕ) : ‖F_lp i‖ ≤ R := by
    have h1 : ‖F_lp i‖ ^ p ≤ max C 0 :=
      (hF_pow i).le.trans ((hbdd i).trans (le_max_left C 0))
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1
      (by positivity : 0 ≤ 1 / p)
    have h3 : (‖F_lp i‖ ^ p) ^ (1 / p) = ‖F_lp i‖ := by
      rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    rwa [h3] at h2
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp (ModelE n) pE dV)) :=
    Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ)
      (E := ModelE n) (μ := dV) (p := pE) hpE1 ENNReal.ofReal_ne_top
  have hwball_cpt :
      IsCompact (toWeakSpace ℝ (Lp (ModelE n) pE dV) '' closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hwball_seq :
      IsSeqCompact (toWeakSpace ℝ (Lp (ModelE n) pE dV) '' closedBall 0 R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hwball_cpt
  obtain ⟨_, ⟨R_lp, _, rfl⟩, φ, hφ, hweak⟩ := hwball_seq
    (x := fun i ↦ toWeakSpace ℝ (Lp (ModelE n) pE dV) (F_lp i))
    (fun i ↦ ⟨F_lp i, mem_closedBall_zero_iff.mpr (hbdd_F i), rfl⟩)
  let r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
    fun x ↦ (globalBorelFrame (n := n) (M := M) x).symm (R_lp x)
  have hr_frame : (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x)) = R_lp := by
    ext x; simp [r]
  have hr_meas : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x)) dV := by
    rw [hr_frame]; exact Lp.aestronglyMeasurable R_lp
  have hr_dir : HasBoundedDirichletIntegral p r := by
    rw [hasBoundedDirichletIntegral_iff]
    exact (Lp.memLp R_lp).norm.ae_eq (Eventually.of_forall fun x ↦ by simp [r])
  let K (m : ℕ) : Set (Lp (ModelE n) pE dV) :=
    {y | ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      S.Nonempty ∧ (∀ i ∈ S, m ≤ i) ∧ (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧
      y = ∑ i ∈ S, w i • F_lp i}
  have hK_conv (m : ℕ) : Convex ℝ (K m) := by
    rintro y₁ ⟨S₁, w₁, hS₁_ne, hS₁_ge, hw₁_nn, hw₁_sum, rfl⟩
      y₂ ⟨S₂, w₂, _, hS₂_ge, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
    let w₁' (i : ℕ) : ℝ := if i ∈ S₁ then w₁ i else 0
    let w₂' (i : ℕ) : ℝ := if i ∈ S₂ then w₂ i else 0
    refine ⟨S₁ ∪ S₂, fun i ↦ a * w₁' i + b * w₂' i, hS₁_ne.mono Finset.subset_union_left,
      fun i hi ↦ ?_, fun i _ ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hi with h1 | h2
      · exact hS₁_ge i h1
      · exact hS₂_ge i h2
    · have h1 : 0 ≤ w₁' i := by
        dsimp only [w₁']; split_ifs with h <;> [exact hw₁_nn i h; exact le_rfl]
      have h2 : 0 ≤ w₂' i := by
        dsimp only [w₂']; split_ifs with h <;> [exact hw₂_nn i h; exact le_rfl]
      positivity
    · have hsum₁ : ∑ i ∈ S₁ ∪ S₂, w₁' i = ∑ i ∈ S₁, w₁ i := by
        rw [← Finset.sum_subset Finset.subset_union_left
          (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim)]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim
      have hsum₂ : ∑ i ∈ S₁ ∪ S₂, w₂' i = ∑ i ∈ S₂, w₂ i := by
        rw [← Finset.sum_subset Finset.subset_union_right
          (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim)]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum₁, hsum₂,
        hw₁_sum, hw₂_sum, mul_one, mul_one, hab]
    · have hsum₁ : ∑ i ∈ S₁ ∪ S₂, w₁' i • F_lp i = ∑ i ∈ S₁, w₁ i • F_lp i := by
        rw [← Finset.sum_subset Finset.subset_union_left
          (fun i _ hi ↦ by simp [w₁', ite_eq_right_iff.mpr fun h ↦ (hi h).elim])]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [w₁', ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      have hsum₂ : ∑ i ∈ S₁ ∪ S₂, w₂' i • F_lp i = ∑ i ∈ S₂, w₂ i • F_lp i := by
        rw [← Finset.sum_subset Finset.subset_union_right
          (fun i _ hi ↦ by simp [w₂', ite_eq_right_iff.mpr fun h ↦ (hi h).elim])]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [w₂', ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum₁, hsum₂]
  have hR_mem_cl (m : ℕ) : R_lp ∈ closure (K m) := by
    have hmem_weak : toWeakSpace ℝ (Lp (ModelE n) pE dV) R_lp ∈
        closure (toWeakSpace ℝ (Lp (ModelE n) pE dV) '' K m) := by
      refine mem_closure_of_tendsto hweak (eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩)
      refine mem_image_of_mem _ ⟨{φ j}, fun _ ↦ 1, Finset.singleton_nonempty _,
        fun i hi ↦ ?_, fun _ _ ↦ zero_le_one, by simp, by simp⟩
      rw [Finset.mem_singleton.mp hi]
      exact hj.trans (hφ.id_le j)
    rw [← (hK_conv m).toWeakSpace_closure ℝ] at hmem_weak
    exact (toWeakSpace ℝ (Lp (ModelE n) pE dV)).injective.mem_set_image.mp hmem_weak
  have hex (m : ℕ) : ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      S.Nonempty ∧ (∀ i ∈ S, m ≤ i) ∧ (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧
      ‖(∑ i ∈ S, w i • F_lp i) - R_lp‖ < 1 / ((m : ℝ) + 1) := by
    obtain ⟨y, ⟨S, w, hSne, hSge, hwnn, hwsum, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.mp (hR_mem_cl m) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨S, w, hSne, hSge, hwnn, hwsum, by rwa [dist_comm, dist_eq_norm] at hy⟩
  choose SSeq wSeq hSne hSge hwnn hwsum hnorm_lt using hex
  let rSeq (m : ℕ) : M → ℝ := ∑ i ∈ SSeq m, wSeq m i • uSeq i
  let grSeq (m : ℕ) : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
    ∑ i ∈ SSeq m, wSeq m i • gSeq i
  have hdiff_ae (m : ℕ) :
      (fun x ↦ ‖(↑((∑ i ∈ SSeq m, wSeq m i • F_lp i) - R_lp) : M → ModelE n) x‖ ^ p) =ᵐ[dV]
        fun x ↦ ‖grSeq m x - r x‖ ^ p := by
    filter_upwards [Lp.coeFn_sub (∑ i ∈ SSeq m, wSeq m i • F_lp i) R_lp,
      coeFn_finset_sum_smul_toLp hF_lp (SSeq m) (wSeq m)] with x hsub hsum
    have hr_x : R_lp x = globalBorelFrame (n := n) (M := M) x (r x) := by simp [r]
    change ‖(↑((∑ i ∈ SSeq m, wSeq m i • F_lp i) - R_lp) : M → ModelE n) x‖ ^ p =
      ‖grSeq m x - r x‖ ^ p
    rw [hsub, Pi.sub_apply, hsum, hr_x, ← map_sub, LinearIsometryEquiv.norm_map]
  have hint_diff (m : ℕ) : Integrable (fun x ↦ ‖grSeq m x - r x‖ ^ p) dV := by
    have h0 := (Lp.memLp ((∑ i ∈ SSeq m, wSeq m i • F_lp i) - R_lp)).integrable_norm_rpow
      hpE0 ENNReal.ofReal_ne_top
    simp only [pE, ENNReal.toReal_ofReal hp0.le] at h0
    exact h0.congr (hdiff_ae m)
  have hint_eq (m : ℕ) :
      ∫ x, ‖grSeq m x - r x‖ ^ p ∂dV = ‖(∑ i ∈ SSeq m, wSeq m i • F_lp i) - R_lp‖ ^ p := by
    rw [← integral_congr_ae (hdiff_ae m)]
    have h0 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
      ((∑ i ∈ SSeq m, wSeq m i • F_lp i) - R_lp)
    simpa only [pE, ENNReal.toReal_ofReal hp0.le] using h0
  refine ⟨r, rSeq, grSeq, hr_dir, hr_meas,
    fun m ↦ ⟨SSeq m, wSeq m, hSne m, hSge m, hwnn m, hwsum m, rfl, rfl⟩,
    hint_diff, ?_⟩
  have h1 : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) ^ p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using
      tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (Or.inr hp0.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun m ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (fun m ↦ ?_)
  rw [hint_eq m]
  exact Real.rpow_le_rpow (norm_nonneg _) (hnorm_lt m).le hp0.le

end MazurGradient

/-! ### 3. Diagonal `L^p` Closure and Local-to-Global Completeness of `W_{p, loc}^1(M)` -/

section LocalToGlobalCompleteness

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private lemma tendsto_rpow_diff_pair {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p) μ)
    (hg_meas : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) μ)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hint_u : ∀ m, Integrable (fun x ↦ |uSeq m x - u x| ^ p) μ)
    (hint_g : ∀ m, Integrable (fun x ↦ ‖gSeq m x - g x‖ ^ p) μ)
    (hconv_u : Tendsto (fun m ↦ ∫ x, |uSeq m x - u x| ^ p ∂μ) atTop (𝓝 0))
    (hconv_g : Tendsto (fun m ↦ ∫ x, ‖gSeq m x - g x‖ ^ p ∂μ) atTop (𝓝 0))
    {P : (M → ℝ) → Prop}
    (hP : ∀ m, ∃ φ : ℕ → M → ℝ,
      (∀ k, P (φ k) ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, Integrable (fun x ↦ |φ k x - uSeq m x| ^ p) μ) ∧
      (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p) μ) ∧
      Tendsto (fun k ↦ ∫ x, |φ k x - uSeq m x| ^ p ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p ∂μ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → M → ℝ,
      (∀ j, P (ψ j) ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ψ j)) ∧
      (∀ j, Integrable (fun x ↦ |ψ j x - u x| ^ p) μ) ∧
      (∀ j, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (ψ j) x - g x‖ ^ p) μ) ∧
      Tendsto (fun j ↦ ∫ x, |ψ j x - u x| ^ p ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (ψ j) x - g x‖ ^ p ∂μ) atTop (𝓝 0) := by
  have hex (j : ℕ) : ∃ ψ : M → ℝ,
      (P ψ ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) ∧
      Integrable (fun x ↦ |ψ x - u x| ^ p) μ ∧
      Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) ψ x - g x‖ ^ p) μ ∧
      ∫ x, |ψ x - u x| ^ p ∂μ < 2 ^ p * (2 / ((j : ℝ) + 1)) ∧
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) ψ x - g x‖ ^ p ∂μ < 2 ^ p * (2 / ((j : ℝ) + 1)) := by
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hconv_u ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hconv_g ε hε
    let m := max N₁ N₂
    have hmu : ∫ x, |uSeq m x - u x| ^ p ∂μ < ε := by
      have h := hN₁ m (le_max_left _ _)
      have hnn : 0 ≤ ∫ x, |uSeq m x - u x| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      simpa [Real.dist_eq, abs_of_nonneg hnn] using h
    have hmg : ∫ x, ‖gSeq m x - g x‖ ^ p ∂μ < ε := by
      have h := hN₂ m (le_max_right _ _)
      have hnn : 0 ≤ ∫ x, ‖gSeq m x - g x‖ ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      simpa [Real.dist_eq, abs_of_nonneg hnn] using h
    obtain ⟨φ, hφP, hint_φu, hint_φg, hconv_φu, hconv_φg⟩ := hP m
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hconv_φu ε hε
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hconv_φg ε hε
    let k := max K₁ K₂
    have hku : ∫ x, |φ k x - uSeq m x| ^ p ∂μ < ε := by
      have h := hK₁ k (le_max_left _ _)
      have hnn : 0 ≤ ∫ x, |φ k x - uSeq m x| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      simpa [Real.dist_eq, abs_of_nonneg hnn] using h
    have hkg : ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p ∂μ < ε := by
      have h := hK₂ k (le_max_right _ _)
      have hnn : 0 ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      simpa [Real.dist_eq, abs_of_nonneg hnn] using h
    have hu_le (x : M) :
        |φ k x - u x| ^ p ≤ 2 ^ p * (|φ k x - uSeq m x| ^ p + |uSeq m x - u x| ^ p) := by
      have htri : |φ k x - u x| ≤ |φ k x - uSeq m x| + |uSeq m x - u x| := by
        have heq : φ k x - u x = (φ k x - uSeq m x) + (uSeq m x - u x) := by ring
        rw [heq]; exact abs_add_le _ _
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le)
    have hg_le (x : M) :
        ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ≤
          2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p + ‖gSeq m x - g x‖ ^ p) := by
      have htri : ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ≤
          ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ + ‖gSeq m x - g x‖ := by
        have heq : mgradient (𝓡∂ (n + 1)) (φ k) x - g x =
            (mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x) + (gSeq m x - g x) := by abel
        rw [heq]; exact norm_add_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le)
    have hdom_u : Integrable
        (fun x ↦ 2 ^ p * (|φ k x - uSeq m x| ^ p + |uSeq m x - u x| ^ p)) μ :=
      ((hint_φu k).add (hint_u m)).const_mul (2 ^ p)
    have hdom_g : Integrable
        (fun x ↦ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p +
          ‖gSeq m x - g x‖ ^ p)) μ :=
      ((hint_φg k).add (hint_g m)).const_mul (2 ^ p)
    have hint_ψu : Integrable (fun x ↦ |φ k x - u x| ^ p) μ := by
      have hmeas : AEStronglyMeasurable (fun x ↦ |φ k x - u x| ^ p) μ := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
        exact hcont.comp_aestronglyMeasurable
          (((hφP k).2.continuous.aestronglyMeasurable).sub hu_lp.aestronglyMeasurable)
      refine hdom_u.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hu_le x
    have hint_ψg : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) μ := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) μ := by
        have hΦφ := aestronglyMeasurable_globalBorelFrame_mgradient
          ((hφP k).2.of_le (by decide)) μ
        have heq : (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) =
            fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (φ k) x) -
              globalBorelFrame (n := n) (M := M) x (g x)‖ ^ p := by
          ext x; simp [← map_sub]
        rw [heq]
        have hcont : Continuous (fun v : ModelE n ↦ ‖v‖ ^ p) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
        exact hcont.comp_aestronglyMeasurable (hΦφ.sub hg_meas)
      refine hdom_g.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hg_le x
    refine ⟨φ k, hφP k, hint_ψu, hint_ψg, ?_, ?_⟩
    · calc ∫ x, |φ k x - u x| ^ p ∂μ
          ≤ ∫ x, 2 ^ p * (|φ k x - uSeq m x| ^ p + |uSeq m x - u x| ^ p) ∂μ :=
            integral_mono hint_ψu hdom_u hu_le
        _ = 2 ^ p * ((∫ x, |φ k x - uSeq m x| ^ p ∂μ) + ∫ x, |uSeq m x - u x| ^ p ∂μ) := by
            rw [integral_const_mul, integral_add (hint_φu k) (hint_u m)]
        _ < 2 ^ p * (ε + ε) :=
            mul_lt_mul_of_pos_left (add_lt_add hku hmu) (Real.rpow_pos_of_pos zero_lt_two p)
        _ = 2 ^ p * (2 / ((j : ℝ) + 1)) := by dsimp [ε]; ring
    · calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂μ
          ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p +
              ‖gSeq m x - g x‖ ^ p) ∂μ :=
            integral_mono hint_ψg hdom_g hg_le
        _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - gSeq m x‖ ^ p ∂μ) +
              ∫ x, ‖gSeq m x - g x‖ ^ p ∂μ) := by
            rw [integral_const_mul, integral_add (hint_φg k) (hint_g m)]
        _ < 2 ^ p * (ε + ε) :=
            mul_lt_mul_of_pos_left (add_lt_add hkg hmg) (Real.rpow_pos_of_pos zero_lt_two p)
        _ = 2 ^ p * (2 / ((j : ℝ) + 1)) := by dsimp [ε]; ring
  choose ψ hψP hint_ψu hint_ψg hlt_u hlt_g using hex
  have hlim0 : Tendsto (fun j : ℕ ↦ 2 ^ p * (2 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (2 : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have h2 : (fun j : ℕ ↦ 2 ^ p * (2 / ((j : ℝ) + 1))) =
        fun j : ℕ ↦ 2 ^ p * ((2 : ℝ) * (1 / ((j : ℝ) + 1))) := by
      ext j; ring
    rw [h2]
    simpa using h1.const_mul (2 ^ p)
  refine ⟨ψ, hψP, hint_ψu, hint_ψg, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun j ↦ (hlt_u j).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (fun j ↦ (hlt_g j).le)

/-- Diagonal norm-closedness of `HasWeakMGradientOn p U`. -/
theorem HasWeakMGradientOn.of_tendsto {p : ℝ} (hp : 0 < p) {U : Set M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ∀ m, HasWeakMGradientOn p U (uSeq m) (gSeq m))
    (hint_u : ∀ m, IntegrableOn (fun x ↦ |uSeq m x - u x| ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ m, IntegrableOn (fun x ↦ ‖gSeq m x - g x‖ ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun m ↦ ∫ x in U, |uSeq m x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun m ↦ ∫ x in U, ‖gSeq m x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    HasWeakMGradientOn p U u g := by
  obtain ⟨ψ, hψ, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩ :=
    tendsto_rpow_diff_pair (P := fun _ ↦ True) hp hu_lp hg_meas hint_u hint_g hconv_u hconv_g
      fun m ↦ by
        rcases hasWeakMGradientOn_iff.mp (hW m) with ⟨_, _, φ, hφ, hu, hg, hcu, hcg⟩
        exact ⟨φ, fun k ↦ ⟨trivial, hφ k⟩, hu, hg, hcu, hcg⟩
  exact hasWeakMGradientOn_iff.mpr
    ⟨hu_lp, hg_lp, ψ, fun j ↦ (hψ j).2, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩

/-- Diagonal norm-closedness of `MemW1pZeroRel p U K`. -/
private theorem MemW1pZeroRel.of_tendsto {p : ℝ} (hp : 0 < p) {U K : Set M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ∀ m, MemW1pZeroRel p U K (uSeq m) (gSeq m))
    (hint_u : ∀ m, IntegrableOn (fun x ↦ |uSeq m x - u x| ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ m, IntegrableOn (fun x ↦ ‖gSeq m x - g x‖ ^ p) U
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun m ↦ ∫ x in U, |uSeq m x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun m ↦ ∫ x in U, ‖gSeq m x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemW1pZeroRel p U K u g := by
  obtain ⟨ψ, hψ, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩ :=
    tendsto_rpow_diff_pair (P := IsSmoothVanishingNear (n := n) K)
      hp hu_lp hg_meas hint_u hint_g hconv_u hconv_g
      fun m ↦ by
        rcases memW1pZeroRel_iff.mp (hW m) with ⟨_, _, φ, hφ, hu, hg, hcu, hcg⟩
        exact ⟨φ, fun k ↦ ⟨hφ k, (isSmoothVanishingNear_iff.mp (hφ k)).1⟩, hu, hg, hcu, hcg⟩
  exact memW1pZeroRel_iff.mpr
    ⟨hu_lp, hg_lp, ψ, fun j ↦ (hψ j).1, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩

/-- Diagonal norm-closedness of `MemW1pZeroOn p Ω`. -/
private theorem MemW1pZeroOn.of_tendsto {p : ℝ} (hp : 0 < p) {Ω : Set M}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_lp : MemLp u (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hg_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ∀ m, MemW1pZeroOn p Ω (uSeq m) (gSeq m))
    (hint_u : ∀ m, Integrable (fun x ↦ |uSeq m x - u x| ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : ∀ m, Integrable (fun x ↦ ‖gSeq m x - g x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hconv_u : Tendsto (fun m ↦ ∫ x, |uSeq m x - u x| ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hconv_g : Tendsto (fun m ↦ ∫ x, ‖gSeq m x - g x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) :
    MemW1pZeroOn p Ω u g := by
  obtain ⟨ψ, hψ, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩ :=
    tendsto_rpow_diff_pair (P := IsSmoothCompactSupportOn (n := n) Ω)
      hp hu_lp hg_meas hint_u hint_g hconv_u hconv_g
      fun m ↦ by
        rcases memW1pZeroOn_iff.mp (hW m) with ⟨_, _, φ, hφ, hu, hg, hcu, hcg⟩
        exact ⟨φ, fun k ↦ ⟨hφ k, (isSmoothCompactSupportOn_iff.mp (hφ k)).1⟩, hu, hg, hcu, hcg⟩
  exact memW1pZeroOn_iff.mpr
    ⟨hu_lp, hg_lp, ψ, fun j ↦ (hψ j).1, hint_ψu, hint_ψg, hconv_ψu, hconv_ψg⟩

/-- **Local-to-global completeness of `W_{p, loc}^1(M)`** (`main.tex:519–535, 865–879, 1046–1068,
1098–1122`): if `Ω : ℕ → Set M` is an increasing open exhaustion of `M` and `(v_m, gv_m)` is a
sequence in `W_p^1(Ω_i)` for every `i` such that `∫_M ‖gv_m - r‖^p dV → 0` and `v_m` is
`L^p(Ω_i)`-Cauchy for every `i`, then there exists `v : M → ℝ` with `(v, r) ∈ W_{p, loc}^1(M)`
such that `(v_m, gv_m) → (v, r)` in `W_p^1(Ω_i)` for every `i` and in `W_p^1(V)` for every
pre-compact open set `V ⊆ M`. -/
theorem exists_hasWeakMGradientLoc_of_cauchy_on_exhaustion {p : ℝ} (hp : 1 < p)
    {Ω : ℕ → Set M} (hΩ_open : ∀ i, IsOpen (Ω i))
    (hΩ_mono : ∀ i, Ω i ⊆ Ω (i + 1)) (hΩ_cov : ⋃ i, Ω i = univ)
    {vSeq : ℕ → M → ℝ} {gvSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hv_on : ∀ i m, HasWeakMGradientOn p (Ω i) (vSeq m) (gvSeq m))
    {r : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hr_dir : HasBoundedDirichletIntegral p r)
    (hr_meas : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_int : ∀ m, Integrable (fun x ↦ ‖gvSeq m x - r x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hr_tendsto : Tendsto (fun m ↦ ∫ x, ‖gvSeq m x - r x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0))
    (hcauchy : ∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
      ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) < ε) :
    ∃ v : M → ℝ,
      HasWeakMGradientLoc p v r ∧
      (∀ i, HasWeakMGradientOn p (Ω i) v r) ∧
      (∀ i m, IntegrableOn (fun x ↦ |vSeq m x - v x| ^ p) (Ω i)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ i, Tendsto (fun m ↦ ∫ x in Ω i, |vSeq m x - v x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) ∧
      (∀ V : Set M, IsOpen V → IsCompact (closure V) →
        (∀ m, IntegrableOn (fun x ↦ |vSeq m x - v x| ^ p) V
          (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
        Tendsto (fun m ↦ ∫ x in V, |vSeq m x - v x| ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ x in V, ‖gvSeq m x - r x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)) := by
  classical
  let _ := TauCeti.Manifold.fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hΩ_monotone : Monotone Ω := monotone_nat_of_le_succ hΩ_mono
  have hv_lp (i m : ℕ) : MemLp (vSeq m) pE (dV.restrict (Ω i)) := (hv_on i m).memLp_u
  let U_lp (i m : ℕ) : Lp ℝ pE (dV.restrict (Ω i)) := (hv_lp i m).toLp (vSeq m)
  have hU_diff_pow (i m l : ℕ) :
      ‖U_lp i m - U_lp i l‖ ^ p = ∫ x in Ω i, |vSeq m x - vSeq l x| ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (U_lp i m - U_lp i l)
    simp only [pE, ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U_lp i m) (U_lp i l), (hv_lp i m).coeFn_toLp,
      (hv_lp i l).coeFn_toLp] with x hsub hm hl
    change ‖(↑(U_lp i m - U_lp i l) : M → ℝ) x‖ ^ p = |vSeq m x - vSeq l x| ^ p
    rw [hsub, Pi.sub_apply, hm, hl, Real.norm_eq_abs]
  have hU_cauchy (i : ℕ) : CauchySeq (U_lp i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy i (ε ^ p) (Real.rpow_pos_of_pos hε p)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖U_lp i m - U_lp i l‖ ^ p < ε ^ p := by
      rw [hU_diff_pow i m l]; exact hN m hm l hl
    have hle := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hlt
      (by positivity : 0 < 1 / p)
    have h1 : (‖U_lp i m - U_lp i l‖ ^ p) ^ (1 / p) = ‖U_lp i m - U_lp i l‖ := by
      rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    have h2 : (ε ^ p) ^ (1 / p) = ε := by
      rw [one_div]; exact Real.rpow_rpow_inv hε.le hp0.ne'
    rwa [h1, h2] at hle
  choose V_lp hV_tendsto using fun i ↦ cauchySeq_tendsto_of_complete (hU_cauchy i)
  have hV_int_conv (i : ℕ) :
      (∀ m, IntegrableOn (fun x ↦ |vSeq m x - V_lp i x| ^ p) (Ω i) dV) ∧
      Tendsto (fun m ↦ ∫ x in Ω i, |vSeq m x - V_lp i x| ^ p ∂dV) atTop (𝓝 0) := by
    have hae (m : ℕ) :
        (fun x ↦ ‖(↑(U_lp i m - V_lp i) : M → ℝ) x‖ ^ p) =ᵐ[dV.restrict (Ω i)]
          fun x ↦ |vSeq m x - V_lp i x| ^ p := by
      filter_upwards [Lp.coeFn_sub (U_lp i m) (V_lp i), (hv_lp i m).coeFn_toLp] with x hsub hm
      rw [hsub, Pi.sub_apply, hm, Real.norm_eq_abs]
    have hint (m : ℕ) : IntegrableOn (fun x ↦ |vSeq m x - V_lp i x| ^ p) (Ω i) dV := by
      have h0 := (Lp.memLp (U_lp i m - V_lp i)).integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
      simp only [pE, ENNReal.toReal_ofReal hp0.le] at h0
      exact h0.congr (hae m)
    have heq (m : ℕ) :
        ∫ x in Ω i, |vSeq m x - V_lp i x| ^ p ∂dV = ‖U_lp i m - V_lp i‖ ^ p := by
      rw [← integral_congr_ae (hae m)]
      have h0 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (U_lp i m - V_lp i)
      simpa only [pE, ENNReal.toReal_ofReal hp0.le] using h0
    refine ⟨hint, ?_⟩
    simp_rw [heq]
    have hnorm0 : Tendsto (fun m ↦ ‖U_lp i m - V_lp i‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hV_tendsto i)
    simpa [Real.zero_rpow hp0.ne'] using hnorm0.rpow_const (Or.inr hp0.le)
  have hV_compat (k i : ℕ) (hki : k ≤ i) :
      (V_lp k : M → ℝ) =ᵐ[dV.restrict (Ω k)] (V_lp i : M → ℝ) := by
    have hsub : Ω k ⊆ Ω i := hΩ_monotone hki
    have hU_ki : Tendsto (fun m ↦ (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
        (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl)) (U_lp i m))
        atTop (𝓝 ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
        (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl)) (V_lp i))) :=
      ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
        (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl)).continuous.tendsto
        (V_lp i)).comp (hV_tendsto i)
    have hU_eq (m : ℕ) :
        (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
          (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
          (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl)) (U_lp i m) =
        U_lp k m := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
          (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
          (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl) (U_lp i m),
        ae_mono (Measure.restrict_mono hsub le_rfl) (hv_lp i m).coeFn_toLp,
        (hv_lp k m).coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]
    simp_rw [hU_eq] at hU_ki
    have hV_eq := tendsto_nhds_unique (hV_tendsto k) hU_ki
    rw [hV_eq]
    exact Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
      (μ := dV.restrict (Ω k)) (ν := dV.restrict (Ω i)) (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono hsub le_rfl) (V_lp i)
  have hcover (x : M) : ∃ i : ℕ, x ∈ Ω i :=
    mem_iUnion.mp (hΩ_cov ▸ mem_univ x)
  let idx (x : M) : ℕ := Nat.find (hcover x)
  let v (x : M) : ℝ := V_lp (idx x) x
  have hv_ae_eq (i : ℕ) : v =ᵐ[dV.restrict (Ω i)] (V_lp i : M → ℝ) := by
    have hall : ∀ᵐ x ∂dV, ∀ k : ℕ, k ≤ i → x ∈ Ω k → V_lp k x = V_lp i x := by
      rw [ae_all_iff]
      intro k
      by_cases hki : k ≤ i
      · have h1 := (ae_restrict_iff' (hΩ_open k).measurableSet).mp (hV_compat k i hki)
        filter_upwards [h1] with x hx _ hxk
        exact hx hxk
      · exact Eventually.of_forall fun _ h ↦ (hki h).elim
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem (hΩ_open i).measurableSet]
      with x hx hxi
    exact hx (idx x) (Nat.find_min' (hcover x) hxi) (Nat.find_spec (hcover x))
  have hv_int_Ω (i m : ℕ) : IntegrableOn (fun x ↦ |vSeq m x - v x| ^ p) (Ω i) dV := by
    refine ((hV_int_conv i).1 m).congr ?_
    filter_upwards [hv_ae_eq i] with x hx
    rw [hx]
  have hv_conv_Ω (i : ℕ) :
      Tendsto (fun m ↦ ∫ x in Ω i, |vSeq m x - v x| ^ p ∂dV) atTop (𝓝 0) := by
    refine ((hV_int_conv i).2).congr fun m ↦ integral_congr_ae ?_
    filter_upwards [hv_ae_eq i] with x hx
    rw [hx]
  have hW_Ω (i : ℕ) : HasWeakMGradientOn p (Ω i) v r := by
    have hv_lp_i : MemLp v pE (dV.restrict (Ω i)) :=
      (Lp.memLp (V_lp i)).ae_eq (hv_ae_eq i).symm
    have hr_lp_i : MemLp (fun x ↦ ‖r x‖) pE (dV.restrict (Ω i)) :=
      (hasBoundedDirichletIntegral_iff.mp hr_dir).mono_measure Measure.restrict_le_self
    have hr_meas_i : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x (r x)) (dV.restrict (Ω i)) :=
      hr_meas.mono_measure Measure.restrict_le_self
    have hr_int_i (m : ℕ) : IntegrableOn (fun x ↦ ‖gvSeq m x - r x‖ ^ p) (Ω i) dV :=
      (hr_int m).integrableOn
    have hr_conv_i : Tendsto (fun m ↦ ∫ x in Ω i, ‖gvSeq m x - r x‖ ^ p ∂dV) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tendsto
        (fun m ↦ setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (fun m ↦ setIntegral_le_integral (hr_int m)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    exact HasWeakMGradientOn.of_tendsto hp0 hv_lp_i hr_lp_i hr_meas_i (hv_on i)
      (hv_int_Ω i) hr_int_i (hv_conv_Ω i) hr_conv_i
  have hex_superset (V : Set M) (hVc : IsCompact (closure V)) : ∃ i : ℕ, V ⊆ Ω i := by
    obtain ⟨t, ht⟩ := hVc.elim_finite_subcover Ω hΩ_open (by rw [hΩ_cov]; exact subset_univ _)
    refine ⟨t.sup id, subset_closure.trans (ht.trans ?_)⟩
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨j, hjt, hxj⟩
    exact hΩ_monotone (Finset.le_sup (f := id) hjt) hxj
  have hloc : HasWeakMGradientLoc p v r := by
    rw [hasWeakMGradientLoc_iff]
    intro V _ hVc
    obtain ⟨i, hVi⟩ := hex_superset V hVc
    exact (hW_Ω i).mono hVi
  refine ⟨v, hloc, hW_Ω, hv_int_Ω, hv_conv_Ω, fun V _ hVc ↦ ?_⟩
  obtain ⟨i, hVi⟩ := hex_superset V hVc
  refine ⟨fun m ↦ (hv_int_Ω i m).mono_set hVi, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv_conv_Ω i)
      (fun m ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      (fun m ↦ setIntegral_mono_set (hv_int_Ω i m)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Eventually.of_forall hVi))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tendsto
      (fun m ↦ setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      (fun m ↦ setIntegral_le_integral (hr_int m)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))

end LocalToGlobalCompleteness

/-! ### 4. Variational Principle for the `p`-Dirichlet Integral -/

section VariationalPrinciple

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]

theorem HasWeakMGradientLoc.aestronglyMeasurable_globalBorelFrame {p : ℝ} (hp : 0 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientLoc p u g) :
    AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) :=
    ModelWithCorners.locallyCompactSpace (𝓡∂ (n + 1))
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  have hex (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) := by
    obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds x
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK_nhds, ?_⟩
    exact hK_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hK_cpt.isClosed)
  choose V hVo hxV hVc using hex
  obtain ⟨s, hs_cnt, hs_cov⟩ := IsLindelof.elim_countable_subcover isLindelof_univ
    V hVo (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  let _ : Countable s := hs_cnt.to_subtype
  have hcov : (⋃ x : s, V x.1) = univ := by
    simpa [iUnion_subtype] using hs_cov
  have hres : AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict (⋃ x : s, V x.1)) :=
    AEStronglyMeasurable.iUnion fun x ↦
      (hasWeakMGradientLoc_iff.mp h (V x.1) (hVo x.1)
        (hVc x.1)).aestronglyMeasurable_globalBorelFrame hp
  rwa [hcov, Measure.restrict_univ] at hres

omit [T2Space M] in
private lemma integrable_norm_mgradient_rpow_of_isSmoothCompactSupport {p : ℝ} (hp : 0 < p)
    {φ : M → ℝ} (hφ : IsSmoothCompactSupport (n := n) φ) :
    Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφ_sm, hφ_cpt⟩
  have hg_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) :=
    (continuous_norm_mgradient (hφ_sm.of_le (by decide))).rpow_const fun _ ↦ Or.inr hp.le
  have hg_supp : HasCompactSupport (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) :=
    hφ_cpt.mono' fun x hx ↦ by_contra fun hnot ↦ hx <| by
      have hgrad0 : mgradient (𝓡∂ (n + 1)) φ x = 0 :=
        mgradient_eq_zero_iff.2 <|
          (notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq.trans mvfderiv_zero
      simp [hgrad0, Real.zero_rpow hp.ne']
  exact hg_cont.integrable_of_hasCompactSupport hg_supp

omit [IsManifold (𝓡∂ (n + 1)) 1 M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] in
private lemma norm_inner_pLaplaceVec_add_smul_le {p : ℝ} (hp : 1 < p) {x : M}
    (u v : TangentSpace (𝓡∂ (n + 1)) x) {t : ℝ} (ht : |t| ≤ 1) :
    ‖inner ℝ (TauCeti.PDE.pLaplaceVec p (u + t • v)) v‖ ≤
      2 ^ p * (‖u‖ ^ p + ‖v‖ ^ p) + ‖v‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [Real.norm_eq_abs]
  have h1 := TauCeti.PDE.abs_inner_pLaplaceVec_le hp (u + t • v) v
  have h2 := TauCeti.Manifold.rpow_sub_one_mul_le_rpow_add_rpow hp
    (norm_nonneg (u + t • v)) (norm_nonneg v)
  have h3 : ‖u + t • v‖ ^ p ≤ 2 ^ p * (‖u‖ ^ p + ‖v‖ ^ p) := by
    have htri : ‖u + t • v‖ ≤ ‖u‖ + ‖v‖ := by
      calc ‖u + t • v‖ ≤ ‖u‖ + |t| * ‖v‖ := by
            simpa [norm_smul] using norm_add_le u (t • v)
        _ ≤ ‖u‖ + 1 * ‖v‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht (norm_nonneg v)) _
        _ = ‖u‖ + ‖v‖ := by ring
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
  exact h1.trans (h2.trans (add_le_add_left h3 _))

omit [IsManifold (𝓡∂ (n + 1)) 1 M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] in
private lemma rpow_add_smul_le_rpow_add_mul_inner_pLaplaceVec {p : ℝ} (hp : 1 < p) {x : M}
    (u v : TangentSpace (𝓡∂ (n + 1)) x) (t : ℝ) :
    ‖u + t • v‖ ^ p ≤
      ‖u‖ ^ p + (p * t) * inner ℝ (TauCeti.PDE.pLaplaceVec p (u + t • v)) v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hp (u + t • v) u
  have hdiff : u - (u + t • v) = -(t • v) := by abel
  rw [hdiff, inner_neg_right, real_inner_smul_right] at hsub
  have h1 : (‖u + t • v‖ ^ p - ‖u‖ ^ p) / p ≤
      t * inner ℝ (TauCeti.PDE.pLaplaceVec p (u + t • v)) v := by
    rw [sub_div]
    linarith
  have h2 := (div_le_iff₀ hp0).mp h1
  linarith

omit [T2Space M] in
private lemma aestronglyMeasurable_inner_pLaplaceVec_add_smul {p : ℝ} (hp : 1 < p)
    {μ : Measure M} {gw gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hgw : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gw x)) μ)
    (hgφ : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gφ x)) μ)
    (t : ℝ) :
    AEStronglyMeasurable
      (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (gw x + t • gφ x)) (gφ x)) μ := by
  have heq : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (gw x + t • gφ x)) (gφ x)) =
      fun x ↦ inner ℝ
        (TauCeti.PDE.pLaplaceVec p
          (globalBorelFrame (n := n) (M := M) x (gw x) +
            t • globalBorelFrame (n := n) (M := M) x (gφ x)))
        (globalBorelFrame (n := n) (M := M) x (gφ x)) := by
    ext x
    have harg : globalBorelFrame (n := n) (M := M) x (gw x + t • gφ x) =
        globalBorelFrame (n := n) (M := M) x (gw x) +
          t • globalBorelFrame (n := n) (M := M) x (gφ x) := by
      rw [map_add, map_smul]
    have hJ : globalBorelFrame (n := n) (M := M) x
        (TauCeti.PDE.pLaplaceVec p (gw x + t • gφ x)) =
        TauCeti.PDE.pLaplaceVec p
          (globalBorelFrame (n := n) (M := M) x (gw x) +
            t • globalBorelFrame (n := n) (M := M) x (gφ x)) := by
      rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.pLaplaceVec_def, map_smul, ← harg,
        LinearIsometryEquiv.norm_map]
    rw [← hJ, LinearIsometryEquiv.inner_map_map]
  rw [heq]
  have hcont : Continuous (fun q : ModelE n × ModelE n ↦
      inner ℝ (TauCeti.PDE.pLaplaceVec p q.1) q.2) :=
    ((TauCeti.PDE.continuous_pLaplaceVec hp).comp continuous_fst).inner continuous_snd
  exact hcont.comp_aestronglyMeasurable ((hgw.add (hgφ.const_smul t)).prodMk hgφ)

omit [T2Space M] in
private lemma integrable_norm_add_smul_rpow {p : ℝ} (hp : 0 < p)
    {μ : Measure M} {gw gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hgw_meas : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gw x)) μ)
    (hgφ_meas : AEStronglyMeasurable (fun x ↦ globalBorelFrame (n := n) (M := M) x (gφ x)) μ)
    (hgw_int : Integrable (fun x ↦ ‖gw x‖ ^ p) μ)
    (hgφ_int : Integrable (fun x ↦ ‖gφ x‖ ^ p) μ) (t : ℝ) :
    Integrable (fun x ↦ ‖gw x + t • gφ x‖ ^ p) μ := by
  have hdom : Integrable (fun x ↦ 2 ^ p * (‖gw x‖ ^ p + |t| ^ p * ‖gφ x‖ ^ p)) μ :=
    (hgw_int.add (hgφ_int.const_mul (|t| ^ p))).const_mul (2 ^ p)
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖gw x + t • gφ x‖ ^ p) μ := by
    have heq : (fun x ↦ ‖gw x + t • gφ x‖ ^ p) =
        fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (gw x) +
          t • globalBorelFrame (n := n) (M := M) x (gφ x)‖ ^ p := by
      ext x; simp [← map_smul, ← map_add]
    rw [heq]
    have hcont : Continuous (fun v : ModelE n ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
    exact hcont.comp_aestronglyMeasurable (hgw_meas.add (hgφ_meas.const_smul t))
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have htri : ‖gw x + t • gφ x‖ ≤ ‖gw x‖ + |t| * ‖gφ x‖ := by
    simpa [norm_smul] using norm_add_le (gw x) (t • gφ x)
  calc ‖gw x + t • gφ x‖ ^ p
      ≤ (‖gw x‖ + |t| * ‖gφ x‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) htri hp.le
    _ ≤ 2 ^ p * (‖gw x‖ ^ p + (|t| * ‖gφ x‖) ^ p) :=
        add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (by positivity) hp.le
    _ = 2 ^ p * (‖gw x‖ ^ p + |t| ^ p * ‖gφ x‖ ^ p) := by
        rw [Real.mul_rpow (abs_nonneg t) (norm_nonneg _)]

private lemma integral_inner_pLaplaceVec_nonneg_of_isMin_dirichlet {p : ℝ} (hp : 1 < p)
    {w : M → ℝ} {gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hw_loc : HasWeakMGradientLoc p w gw) (hw_dir : HasBoundedDirichletIntegral p gw)
    {φ : M → ℝ} (hφ : IsSmoothCompactSupport (n := n) φ)
    (hmin : ∀ t : ℝ, ∫ x, ‖gw x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
      ∫ x, ‖gw x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    0 ≤ ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gw x)) (mgradient (𝓡∂ (n + 1)) φ x)
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hgw_meas := hw_loc.aestronglyMeasurable_globalBorelFrame hp0
  have hφ_sm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ := (isSmoothCompactSupport_iff.mp hφ).1
  have hgrad_meas := aestronglyMeasurable_globalBorelFrame_mgradient
    (hφ_sm.of_le (by decide)) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
  have hgw_int : Integrable (fun x ↦ ‖gw x‖ ^ p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    have h0 := (hasBoundedDirichletIntegral_iff.mp hw_dir).integrable_norm_rpow
      hpE0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h0
    exact h0.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (norm_nonneg (gw x))])
  have hgrad_int := integrable_norm_mgradient_rpow_of_isSmoothCompactSupport hp0 hφ
  have hF_meas (t : ℝ) := aestronglyMeasurable_inner_pLaplaceVec_add_smul hp hgw_meas hgrad_meas t
  have hbound_int : Integrable
      (fun x ↦ 2 ^ p * (‖gw x‖ ^ p + ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) +
        ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    ((hgw_int.add hgrad_int).const_mul (2 ^ p)).add hgrad_int
  have htSeq_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have htSeq_le (k : ℕ) : |1 / ((k : ℝ) + 1)| ≤ 1 := by
    rw [abs_of_pos (htSeq_pos k)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hF_int (k : ℕ) := hbound_int.mono' (hF_meas (1 / ((k : ℝ) + 1)))
    (Eventually.of_forall fun x ↦
      norm_inner_pLaplaceVec_add_smul_le hp (gw x) (mgradient (𝓡∂ (n + 1)) φ x) (htSeq_le k))
  have hF_nonneg (k : ℕ) : 0 ≤ ∫ x, inner ℝ
      (TauCeti.PDE.pLaplaceVec p (gw x + (1 / ((k : ℝ) + 1)) • mgradient (𝓡∂ (n + 1)) φ x))
      (mgradient (𝓡∂ (n + 1)) φ x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
    set t : ℝ := 1 / ((k : ℝ) + 1)
    have hsum_k := integrable_norm_add_smul_rpow hp0 hgw_meas hgrad_meas hgw_int hgrad_int t
    have hrhs_k : Integrable
        (fun x ↦ ‖gw x‖ ^ p + (p * t) * inner ℝ
          (TauCeti.PDE.pLaplaceVec p (gw x + t • mgradient (𝓡∂ (n + 1)) φ x))
          (mgradient (𝓡∂ (n + 1)) φ x))
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      hgw_int.add ((hF_int k).const_mul (p * t))
    have hle := integral_mono hsum_k hrhs_k fun x ↦
      rpow_add_smul_le_rpow_add_mul_inner_pLaplaceVec hp (gw x) (mgradient (𝓡∂ (n + 1)) φ x) t
    rw [integral_add hgw_int ((hF_int k).const_mul (p * t)), integral_const_mul] at hle
    have hmin_k := hmin t
    have hmul_nonneg : 0 ≤ (p * t) * ∫ x, inner ℝ
        (TauCeti.PDE.pLaplaceVec p (gw x + t • mgradient (𝓡∂ (n + 1)) φ x))
        (mgradient (𝓡∂ (n + 1)) φ x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by linarith
    exact nonneg_of_mul_nonneg_right hmul_nonneg (mul_pos hp0 (htSeq_pos k))
  have hlim : Tendsto
      (fun k : ℕ ↦ ∫ x, inner ℝ
        (TauCeti.PDE.pLaplaceVec p (gw x + (1 / ((k : ℝ) + 1)) • mgradient (𝓡∂ (n + 1)) φ x))
        (mgradient (𝓡∂ (n + 1)) φ x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop
      (𝓝 (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gw x + (0 : ℝ) • mgradient (𝓡∂ (n + 1)) φ x))
        (mgradient (𝓡∂ (n + 1)) φ x) ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 ^ p * (‖gw x‖ ^ p + ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) +
        ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p)
      (fun k ↦ hF_meas (1 / ((k : ℝ) + 1))) hbound_int
      (fun k ↦ Eventually.of_forall fun x ↦
        norm_inner_pLaplaceVec_add_smul_le hp (gw x) (mgradient (𝓡∂ (n + 1)) φ x) (htSeq_le k))
      (Eventually.of_forall fun x ↦ ?_)
    have hcont : Continuous (fun t : ℝ ↦ inner ℝ
        (TauCeti.PDE.pLaplaceVec p (gw x + t • mgradient (𝓡∂ (n + 1)) φ x))
        (mgradient (𝓡∂ (n + 1)) φ x)) :=
      ((TauCeti.PDE.continuous_pLaplaceVec hp).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    exact (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using ge_of_tendsto' hlim hF_nonneg

/-- **Variational principle (Neumann space `ℌ`, `main.tex:549, 879`)**: if
`(w, gw) ∈ W_{p, loc}^1(M)` has bounded Dirichlet integral (`1 < p`) and minimizes
`∫_M ‖gw + t • ∇φ‖^p dV` at `t = 0` for all `φ ∈ C_0^∞(M)`, then `(w, gw) ∈ ℌ`
(`MemNeumannHarmonicSpace p w gw`). -/
theorem memNeumannHarmonicSpace_of_isMin_dirichlet {p : ℝ} (hp : 1 < p)
    {w : M → ℝ} {gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hw_loc : HasWeakMGradientLoc p w gw) (hw_dir : HasBoundedDirichletIntegral p gw)
    (hmin : ∀ φ : M → ℝ, IsSmoothCompactSupport (n := n) φ → ∀ t : ℝ,
      ∫ x, ‖gw x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
        ∫ x, ‖gw x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    MemNeumannHarmonicSpace p w gw := by
  rw [memNeumannHarmonicSpace_iff, isWeakPLaplaceNeumannSolution_iff]
  refine ⟨⟨hw_loc, fun φ hφ ↦ ?_⟩, hw_dir⟩
  have hge := integral_inner_pLaplaceVec_nonneg_of_isMin_dirichlet hp hw_loc hw_dir hφ (hmin φ hφ)
  have hle0 := integral_inner_pLaplaceVec_nonneg_of_isMin_dirichlet hp hw_loc hw_dir hφ.neg
    (hmin (-φ) hφ.neg)
  have hgrad_neg : mgradient (𝓡∂ (n + 1)) (-φ) = -mgradient (𝓡∂ (n + 1)) φ := by
    simpa only [neg_one_smul] using mgradient_smul (I := 𝓡∂ (n + 1)) (f := φ) (-1 : ℝ)
  rw [hgrad_neg] at hle0
  simp only [Pi.neg_apply, inner_neg_right, integral_neg] at hle0
  linarith

/-- **Variational principle (interior `p`-harmonicity, `main.tex:1123`)**: if
`(u, gu) ∈ W_{p, loc}^1(M)` has bounded Dirichlet integral (`1 < p`) and minimizes
`∫_M ‖gu + t • ∇φ‖^p dV` at `t = 0` for all `φ ∈ C_0^∞(M \ ∂M)`, then
`IsWeakPLaplaceHarmonicInterior p u gu`. -/
theorem isWeakPLaplaceHarmonicInterior_of_isMin_dirichlet {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu_loc : HasWeakMGradientLoc p u gu) (hu_dir : HasBoundedDirichletIntegral p gu)
    (hmin : ∀ φ : M → ℝ, IsSmoothCompactSupportInterior (n := n) φ → ∀ t : ℝ,
      ∫ x, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
        ∫ x, ‖gu x + t • mgradient (𝓡∂ (n + 1)) φ x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    IsWeakPLaplaceHarmonicInterior p u gu := by
  rw [isWeakPLaplaceHarmonicInterior_iff]
  refine ⟨hu_loc, fun φ hφ ↦ ?_⟩
  have hφ_neg : IsSmoothCompactSupportInterior (n := n) (-φ) := by
    rw [isSmoothCompactSupportInterior_iff, ← isSmoothCompactSupportOn_iff]
    exact hφ.isSmoothCompactSupportOn.neg
  have hge := integral_inner_pLaplaceVec_nonneg_of_isMin_dirichlet hp hu_loc hu_dir
    hφ.isSmoothCompactSupport (hmin φ hφ)
  have hle0 := integral_inner_pLaplaceVec_nonneg_of_isMin_dirichlet hp hu_loc hu_dir
    hφ_neg.isSmoothCompactSupport (hmin (-φ) hφ_neg)
  have hgrad_neg : mgradient (𝓡∂ (n + 1)) (-φ) = -mgradient (𝓡∂ (n + 1)) φ := by
    simpa only [neg_one_smul] using mgradient_smul (I := 𝓡∂ (n + 1)) (f := φ) (-1 : ℝ)
  rw [hgrad_neg] at hle0
  simp only [Pi.neg_apply, inner_neg_right, integral_neg] at hle0
  linarith

end VariationalPrinciple

end Papers.arxiv_2302_13366
