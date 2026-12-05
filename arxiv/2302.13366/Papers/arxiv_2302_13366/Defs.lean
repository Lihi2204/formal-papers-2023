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

public import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector

import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# Definitions for the Dirichlet Problem for the `p`-Laplacian on Riemannian Manifolds

This module formalizes the foundational function spaces, boundary trace relations, weak differential
equation formulations, Neumann harmonic space `ℌ`, and relative variational `p`-capacity introduced
in Section 1 of S. M. Bakiev and A. A. Kon'kov, *"On the existence of solutions of the Dirichlet
problem for `p`-Laplacian on Riemannian manifolds"* (`arXiv:2302.13366v1`).

Let `M` be a complete Riemannian `(n + 1)`-manifold with smooth boundary modeled on the Euclidean
half-space `𝓡∂ (n + 1)` with Riemannian volume measure
`dV = TauCeti.riemannianVolume (𝓡∂ (n + 1)) M`, and let `p > 1`.

## Main declarations

* `Papers.«arxiv-2302.13366».IsSmoothCompactSupport`: smooth functions with compact support
  `C_0^∞(M)`.
* `Papers.«arxiv-2302.13366».IsSmoothCompactSupportOn`: smooth functions with compact support
  contained in an open set `Ω ⊆ M`, `C_0^∞(Ω)`.
* `Papers.«arxiv-2302.13366».IsSmoothCompactSupportInterior`: smooth functions with compact support
  contained in the manifold interior `M \ ∂M`, `C_0^∞(M \ ∂M)`.
* `Papers.«arxiv-2302.13366».IsSmoothVanishingNear`: smooth functions vanishing in an open
  neighborhood of a compact set `K ⊆ M`, `C_0^∞(M, K)`.
* `Papers.«arxiv-2302.13366».HasWeakMGradientOn`: the domain Sobolev space `W_p^1(U)` of pairs
  `(u, g)` on a subset `U ⊆ M`.
* `Papers.«arxiv-2302.13366».HasWeakMGradientLocOn`, `HasWeakMGradientLoc`: the local Sobolev
  spaces `W_{p, loc}^1(U)` and `W_{p, loc}^1(M)`.
* `Papers.«arxiv-2302.13366».MemW1pZeroRel`: the relative closure `W̊_p^1(U, K)` of
  `C_0^∞(M, K) ∩ W_p^1(U)` in `W_p^1(U)`.
* `Papers.«arxiv-2302.13366».EqOnCompactTrace`: the trace equality `φ|_K = ψ` on a compact set
  `K ⊆ M` (Equation (1.4)).
* `Papers.«arxiv-2302.13366».MemW1pZeroOn`, `MemW1pZeroInterior`: the zero-extension Sobolev
  closures `W̊_p^1(Ω)` and `W̊_p^1(M \ ∂M)`.
* `Papers.«arxiv-2302.13366».HasBoundaryTrace`: the Dirichlet boundary condition `u|_{∂M} = h`
  (Equation (1.2)).
* `Papers.«arxiv-2302.13366».IsWeakPLaplaceHarmonicInterior`, `HasBoundedDirichletIntegral`,
  `IsDirichletPLaplaceSolution`: weak solutions of `Δ_p u = 0` in `M \ ∂M` (Equations (1.1),
  (1.6)), bounded Dirichlet integral `∫_M |∇u|^p dV < ∞` (Equation (1.3)), and full solutions of
  Problem (1.1)–(1.3).
* `Papers.«arxiv-2302.13366».IsWeakPLaplaceNeumannSolution`, `MemNeumannHarmonicSpace`: weak
  solutions of `Δ_p u = 0` under the homogeneous Neumann boundary condition `∂u/∂ν|_{∂M} = 0`
  (Equations (1.1), (1.5), (1.6)) and the space `ℌ` of Neumann solutions with bounded Dirichlet
  integral.
* `Papers.«arxiv-2302.13366».compactRelCapacity`, `relCapacity`, `manifoldRelCapacity`: the
  relative variational `p`-capacity `cap_ψ(K, Ω)` for compact `K ⊆ M`, `cap_ψ(E, Ω)` for closed
  `E ⊆ M`, and `cap_ψ(E) = cap_ψ(E, M)`.

## Source correspondence

* `main.tex`, Section 1 (lines 82–356):
  * Equation `\eqref{1.1}` & `\eqref{1.6}`: `IsWeakPLaplaceHarmonicInterior`
  * Equation `\eqref{1.2}`: `HasBoundaryTrace`
  * Equation `\eqref{1.3}`: `HasBoundedDirichletIntegral`
  * Equation `\eqref{1.4}`: `EqOnCompactTrace`
  * Equation `\eqref{1.5}` & `\mathfrak{H}`: `IsWeakPLaplaceNeumannSolution`,
    `MemNeumannHarmonicSpace`
  * Relative capacity `\mathrm{cap}_\psi(K, \Omega)` and
    `\mathrm{cap}_\psi(E, \Omega)`: `compactRelCapacity`, `relCapacity`,
    `manifoldRelCapacity`.
-/

public section

noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

/-! ### 1. Global Borel Orthonormal Frame on Lindelöf Riemannian Manifolds with Boundary -/

section BorelFrame

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma exists_global_borel_orthonormal_frame :
    ∃ Φ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x ≃ₗᵢ[ℝ] ModelE n,
      ∀ {u : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
        ∀ μ : Measure M,
          AEStronglyMeasurable (fun x ↦ Φ x (mgradient (𝓡∂ (n + 1)) u x)) μ := by
  classical
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    let cB : OrthonormalBasis (Fin (n + 1)) ℝ (ModelE n) :=
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    let tr (x : M) : Trivialization (ModelE n) (π (ModelE n) (TangentSpace (𝓡∂ (n + 1)))) :=
      (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).orthonormal cB
    have htr_mem (x : M) : x ∈ (tr x).baseSet := by
      simpa only [tr, Trivialization.orthonormal_baseSet] using
        FiberBundle.mem_baseSet_trivializationAt' (F := ModelE n)
          (E := TangentSpace (𝓡∂ (n + 1))) x
    have htr_norm (x : M) {b : M} (hb : b ∈ (tr x).baseSet)
        (v : TangentSpace (𝓡∂ (n + 1)) b) :
        ‖((tr x) ⟨b, v⟩).2‖ = ‖v‖ := by
      have hb' : b ∈ (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet := by
        simpa only [tr, Trivialization.orthonormal_baseSet] using hb
      have heq := Trivialization.orthonormal_apply
        (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x) cB hb' v
      change ‖((trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).orthonormal cB
        ⟨b, v⟩).2‖ = ‖v‖
      rw [heq]
      simp
    obtain ⟨r, hr_count, hr_cov⟩ := IsLindelof.elim_countable_subcover isLindelof_univ
      (fun x : M ↦ (tr x).baseSet) (fun x ↦ (tr x).open_baseSet)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, htr_mem x⟩)
    have hr_ne : (insert x₀ r).Nonempty := insert_nonempty x₀ r
    have hr_cnt : (insert x₀ r).Countable := hr_count.insert x₀
    obtain ⟨pts, hpts_surj⟩ := Set.Countable.exists_surjective hr_ne hr_cnt
    have hcover (b : M) : ∃ i : ℕ, b ∈ (tr (pts i)).baseSet := by
      have hb : b ∈ ⋃ x ∈ r, (tr x).baseSet := hr_cov (mem_univ b)
      rcases mem_iUnion₂.mp hb with ⟨x, hxr, hbx⟩
      obtain ⟨i, hi⟩ := hpts_surj ⟨x, mem_insert_of_mem x₀ hxr⟩
      refine ⟨i, ?_⟩
      have hpt : (pts i : M) = x := congrArg Subtype.val hi
      rwa [hpt]
    let idx (b : M) : ℕ := Nat.find (hcover b)
    have hidx_mem (b : M) : b ∈ (tr (pts (idx b))).baseSet := Nat.find_spec (hcover b)
    let Φ (b : M) : TangentSpace (𝓡∂ (n + 1)) b ≃ₗᵢ[ℝ] ModelE n :=
      { toLinearEquiv := (tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b)
        norm_map' v := by
          change ‖(tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b) v‖ = ‖v‖
          rw [Trivialization.linearEquivAt_apply]
          exact htr_norm (pts (idx b)) (hidx_mem b) v }
    refine ⟨Φ, fun {u} hu μ ↦ ?_⟩
    have : IsManifold (𝓡∂ (n + 1)) ((0 : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
    have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (ModelE n)
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    have hgrad_cont : Continuous (fun x : M ↦
        (⟨x, mgradient (𝓡∂ (n + 1)) u x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) :=
      (contMDiff_mgradient (I := 𝓡∂ (n + 1)) (n := 0) (by simpa using hu)).continuous
    let piece (i : ℕ) : Set M :=
      (tr (pts i)).baseSet \ ⋃ j < i, (tr (pts j)).baseSet
    have hpiece_meas (i : ℕ) : MeasurableSet (piece i) :=
      (tr (pts i)).open_baseSet.measurableSet.diff <|
        MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
          (tr (pts j)).open_baseSet.measurableSet
    have hmem_piece_iff (b : M) (i : ℕ) : b ∈ piece i ↔ idx b = i := by
      constructor
      · intro ⟨hbi, hnot⟩
        change Nat.find (hcover b) = i
        rw [Nat.find_eq_iff]
        refine ⟨hbi, fun k hki hbk ↦ hnot (mem_iUnion₂.mpr ⟨k, hki, hbk⟩)⟩
      · rintro rfl
        refine ⟨hidx_mem b, fun hmem ↦ ?_⟩
        rcases mem_iUnion₂.mp hmem with ⟨j, hjlt, hbj⟩
        exact Nat.find_min (hcover b) hjlt hbj
    let locFun (i : ℕ) (b : M) : ModelE n :=
      ((tr (pts i)) ⟨b, mgradient (𝓡∂ (n + 1)) u b⟩).2
    have hloc_cont (i : ℕ) : ContinuousOn (locFun i) (tr (pts i)).baseSet := by
      have hcomp : ContinuousOn
          (fun b : M ↦ (tr (pts i)) ⟨b, mgradient (𝓡∂ (n + 1)) u b⟩)
          (tr (pts i)).baseSet :=
        (tr (pts i)).continuousOn_toFun.comp hgrad_cont.continuousOn fun b hb ↦ by
          rw [(tr (pts i)).source_eq]
          exact hb
      exact continuous_snd.comp_continuousOn hcomp
    let approx (N : ℕ) (x : M) : ModelE n :=
      ∑ i ∈ Finset.range N, (piece i).indicator (locFun i) x
    have happrox_meas (N : ℕ) : AEStronglyMeasurable (approx N) μ := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun i _ ↦ ?_
      exact (aestronglyMeasurable_indicator_iff (hpiece_meas i)).mpr
        (((hloc_cont i).mono sdiff_subset).aestronglyMeasurable (hpiece_meas i))
    have htend : ∀ᵐ x ∂μ, Tendsto (fun N ↦ approx N x) atTop
        (𝓝 (Φ x (mgradient (𝓡∂ (n + 1)) u x))) := by
      refine Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const
        (i₀ := idx x + 1) fun N hN ↦ ?_
      dsimp only [approx]
      rw [Finset.sum_eq_single (idx x)]
      · rw [Set.indicator_of_mem ((hmem_piece_iff x (idx x)).mpr rfl)]
        change (locFun (idx x) x) = (tr (pts (idx x))).linearEquivAt ℝ x (hidx_mem x)
            (mgradient (𝓡∂ (n + 1)) u x)
        rw [Trivialization.linearEquivAt_apply]
      · intro i _ hne
        exact Set.indicator_of_notMem (fun hi ↦ hne ((hmem_piece_iff x i).mp hi).symm) _
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_of_succ_le hN))).elim
    exact aestronglyMeasurable_of_tendsto_ae atTop happrox_meas htend
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨fun x ↦ hEmpty.elim x, fun _ _ ↦ ?_⟩
    exact aestronglyMeasurable_zero.congr (Eventually.of_forall fun x ↦ hEmpty.elim x)

/-- Canonical global Borel orthonormal frame trivializing the tangent bundle of a Lindelöf
Riemannian `(n + 1)`-manifold with boundary into `EuclideanSpace ℝ (Fin (n + 1))`. -/
def globalBorelFrame :
    (x : M) → TangentSpace (𝓡∂ (n + 1)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (exists_global_borel_orthonormal_frame (n := n) (M := M)).choose

/-- Trivializing the Riemannian gradient of any `C^1` function via `globalBorelFrame` yields an
`AEStronglyMeasurable` map with respect to any Borel measure `μ` on `M`. -/
theorem aestronglyMeasurable_globalBorelFrame_mgradient {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (μ : Measure M) :
    AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u x)) μ :=
  (exists_global_borel_orthonormal_frame (n := n) (M := M)).choose_spec hu μ

end BorelFrame

/-! ### 2. Smooth Function Classes `C_0^∞(M)`, `C_0^∞(Ω)`, `C_0^∞(M \ ∂M)`, `C_0^∞(M, K)` -/

section SmoothClasses

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- `IsSmoothCompactSupport φ` asserts that `φ ∈ C_0^∞(M)` is a smooth function on `M` with
compact support. -/
def IsSmoothCompactSupport (φ : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ

theorem isSmoothCompactSupport_def (φ : M → ℝ) :
    IsSmoothCompactSupport (n := n) φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ := by
  rw [IsSmoothCompactSupport]

@[simp, grind =]
theorem isSmoothCompactSupport_iff {φ : M → ℝ} :
    IsSmoothCompactSupport (n := n) φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ := by
  rw [IsSmoothCompactSupport]

/-- `IsSmoothCompactSupportOn Ω φ` asserts that `φ ∈ C_0^∞(Ω)` is a smooth function on `M`
with compact topological support contained in `Ω`. -/
def IsSmoothCompactSupportOn (Ω : Set M) (φ : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

theorem isSmoothCompactSupportOn_def (Ω : Set M) (φ : M → ℝ) :
    IsSmoothCompactSupportOn (n := n) Ω φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω := by
  rw [IsSmoothCompactSupportOn]

@[simp, grind =]
theorem isSmoothCompactSupportOn_iff {Ω : Set M} {φ : M → ℝ} :
    IsSmoothCompactSupportOn (n := n) Ω φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω := by
  rw [IsSmoothCompactSupportOn]

theorem isSmoothCompactSupportOn_univ_iff {φ : M → ℝ} :
    IsSmoothCompactSupportOn (n := n) univ φ ↔ IsSmoothCompactSupport (n := n) φ := by
  simp [IsSmoothCompactSupportOn, IsSmoothCompactSupport]

/-- `IsSmoothCompactSupportInterior φ` asserts that `φ ∈ C_0^∞(M \ ∂M)` is a smooth function on
`M` with compact topological support contained in the manifold interior `M \ ∂M`. -/
def IsSmoothCompactSupportInterior (φ : M → ℝ) : Prop :=
  IsSmoothCompactSupportOn (n := n) ((𝓡∂ (n + 1)).interior M) φ

theorem isSmoothCompactSupportInterior_def (φ : M → ℝ) :
    IsSmoothCompactSupportInterior (n := n) φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ (𝓡∂ (n + 1)).interior M := by
  rw [IsSmoothCompactSupportInterior, IsSmoothCompactSupportOn]

@[simp, grind =]
theorem isSmoothCompactSupportInterior_iff {φ : M → ℝ} :
    IsSmoothCompactSupportInterior (n := n) φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ (𝓡∂ (n + 1)).interior M := by
  rw [IsSmoothCompactSupportInterior, IsSmoothCompactSupportOn]

/-- `IsSmoothVanishingNear K φ` asserts that `φ ∈ C_0^∞(M, K)` is a smooth function in `C^∞(M)`
that vanishes identically in some open neighborhood of `K`. -/
def IsSmoothVanishingNear (K : Set M) (φ : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, φ x = 0

theorem isSmoothVanishingNear_def (K : Set M) (φ : M → ℝ) :
    IsSmoothVanishingNear (n := n) K φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, φ x = 0 := by
  rw [IsSmoothVanishingNear]

@[simp, grind =]
theorem isSmoothVanishingNear_iff {K : Set M} {φ : M → ℝ} :
    IsSmoothVanishingNear (n := n) K φ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ ∧ ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, φ x = 0 := by
  rw [IsSmoothVanishingNear]

theorem IsSmoothVanishingNear.mono {K₁ K₂ : Set M} {φ : M → ℝ}
    (h : IsSmoothVanishingNear (n := n) K₂ φ) (hK : K₁ ⊆ K₂) :
    IsSmoothVanishingNear (n := n) K₁ φ := by
  rcases isSmoothVanishingNear_iff.mp h with ⟨hφ, U, hUo, hK₂U, hU0⟩
  exact isSmoothVanishingNear_iff.mpr ⟨hφ, U, hUo, hK.trans hK₂U, hU0⟩

theorem IsSmoothCompactSupportInterior.isSmoothVanishingNear_of_subset_boundary
    {K : Set M} {φ : M → ℝ} (hφ : IsSmoothCompactSupportInterior (n := n) φ)
    (hK : K ⊆ (𝓡∂ (n + 1)).boundary M) :
    IsSmoothVanishingNear (n := n) K φ := by
  rcases isSmoothCompactSupportInterior_iff.mp hφ with ⟨hsm, _, htsupp⟩
  refine isSmoothVanishingNear_iff.mpr
    ⟨hsm, (tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl, ?_, fun x hx ↦ ?_⟩
  · intro x hxK hxsupp
    have hxint : x ∈ (𝓡∂ (n + 1)).interior M := htsupp hxsupp
    exact (ModelWithCorners.disjoint_interior_boundary.le_bot ⟨hxint, hK hxK⟩).elim
  · exact image_eq_zero_of_notMem_tsupport hx

theorem IsSmoothCompactSupport.zero :
    IsSmoothCompactSupport (n := n) (0 : M → ℝ) :=
  isSmoothCompactSupport_iff.mpr ⟨contMDiff_const, HasCompactSupport.zero⟩

theorem IsSmoothCompactSupport.add {φ ψ : M → ℝ}
    (hφ : IsSmoothCompactSupport (n := n) φ) (hψ : IsSmoothCompactSupport (n := n) ψ) :
    IsSmoothCompactSupport (n := n) (φ + ψ) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφs, hφc⟩
  rcases isSmoothCompactSupport_iff.mp hψ with ⟨hψs, hψc⟩
  exact isSmoothCompactSupport_iff.mpr ⟨hφs.add hψs, hφc.add hψc⟩

theorem IsSmoothCompactSupport.smul {φ : M → ℝ} (c : ℝ)
    (hφ : IsSmoothCompactSupport (n := n) φ) :
    IsSmoothCompactSupport (n := n) (c • φ) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφs, hφc⟩
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (c • φ) := by
    change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ((fun _ : M ↦ c) * φ)
    exact contMDiff_const.mul hφs
  exact isSmoothCompactSupport_iff.mpr ⟨hsm, hφc.smul_left⟩

theorem IsSmoothCompactSupport.neg {φ : M → ℝ}
    (hφ : IsSmoothCompactSupport (n := n) φ) :
    IsSmoothCompactSupport (n := n) (-φ) := by
  simpa only [neg_one_smul] using hφ.smul (-1)

theorem IsSmoothCompactSupport.sub {φ ψ : M → ℝ}
    (hφ : IsSmoothCompactSupport (n := n) φ) (hψ : IsSmoothCompactSupport (n := n) ψ) :
    IsSmoothCompactSupport (n := n) (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

theorem IsSmoothCompactSupport.mul_left {φ : M → ℝ}
    (hφ : IsSmoothCompactSupport (n := n) φ) {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) :
    IsSmoothCompactSupport (n := n) (φ * ψ) := by
  rcases isSmoothCompactSupport_iff.mp hφ with ⟨hφs, hφc⟩
  exact isSmoothCompactSupport_iff.mpr ⟨hφs.mul hψ, hφc.mul_right⟩

theorem IsSmoothCompactSupport.mul_right {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ) {ψ : M → ℝ}
    (hψ : IsSmoothCompactSupport (n := n) ψ) :
    IsSmoothCompactSupport (n := n) (φ * ψ) := by
  rcases isSmoothCompactSupport_iff.mp hψ with ⟨hψs, hψc⟩
  exact isSmoothCompactSupport_iff.mpr ⟨hφ.mul hψs, hψc.mul_left⟩

theorem IsSmoothCompactSupportOn.isSmoothCompactSupport {Ω : Set M} {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) :
    IsSmoothCompactSupport (n := n) φ := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, _⟩
  exact isSmoothCompactSupport_iff.mpr ⟨hφs, hφc⟩

theorem IsSmoothCompactSupportOn.mono {Ω₁ Ω₂ : Set M} {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω₁ φ) (hΩ : Ω₁ ⊆ Ω₂) :
    IsSmoothCompactSupportOn (n := n) Ω₂ φ := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, hsupp⟩
  exact isSmoothCompactSupportOn_iff.mpr ⟨hφs, hφc, hsupp.trans hΩ⟩

theorem IsSmoothCompactSupportOn.zero (Ω : Set M) :
    IsSmoothCompactSupportOn (n := n) Ω (0 : M → ℝ) := by
  refine isSmoothCompactSupportOn_iff.mpr ⟨contMDiff_const, HasCompactSupport.zero, ?_⟩
  simp [tsupport]

theorem IsSmoothCompactSupportOn.add {Ω : Set M} {φ ψ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) (hψ : IsSmoothCompactSupportOn (n := n) Ω ψ) :
    IsSmoothCompactSupportOn (n := n) Ω (φ + ψ) := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, hφsupp⟩
  rcases isSmoothCompactSupportOn_iff.mp hψ with ⟨hψs, hψc, hψsupp⟩
  refine isSmoothCompactSupportOn_iff.mpr ⟨hφs.add hψs, hφc.add hψc, ?_⟩
  exact (tsupport_add φ ψ).trans (union_subset hφsupp hψsupp)

theorem IsSmoothCompactSupportOn.smul {Ω : Set M} {φ : M → ℝ} (c : ℝ)
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) :
    IsSmoothCompactSupportOn (n := n) Ω (c • φ) := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, hφsupp⟩
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (c • φ) := by
    change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ((fun _ : M ↦ c) * φ)
    exact contMDiff_const.mul hφs
  refine isSmoothCompactSupportOn_iff.mpr ⟨hsm, hφc.smul_left, ?_⟩
  exact (tsupport_smul_subset_right (fun _ ↦ c) φ).trans hφsupp

theorem IsSmoothCompactSupportOn.neg {Ω : Set M} {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) :
    IsSmoothCompactSupportOn (n := n) Ω (-φ) := by
  simpa only [neg_one_smul] using hφ.smul (-1)

theorem IsSmoothCompactSupportOn.sub {Ω : Set M} {φ ψ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) (hψ : IsSmoothCompactSupportOn (n := n) Ω ψ) :
    IsSmoothCompactSupportOn (n := n) Ω (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

theorem IsSmoothCompactSupportOn.mul_left {Ω : Set M} {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportOn (n := n) Ω φ) {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) :
    IsSmoothCompactSupportOn (n := n) Ω (φ * ψ) := by
  rcases isSmoothCompactSupportOn_iff.mp hφ with ⟨hφs, hφc, hφsupp⟩
  refine isSmoothCompactSupportOn_iff.mpr ⟨hφs.mul hψ, hφc.mul_right, ?_⟩
  exact tsupport_mul_subset_left.trans hφsupp

theorem IsSmoothCompactSupportOn.mul_right {Ω : Set M} {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ) {ψ : M → ℝ}
    (hψ : IsSmoothCompactSupportOn (n := n) Ω ψ) :
    IsSmoothCompactSupportOn (n := n) Ω (φ * ψ) := by
  rcases isSmoothCompactSupportOn_iff.mp hψ with ⟨hψs, hψc, hψsupp⟩
  refine isSmoothCompactSupportOn_iff.mpr ⟨hφ.mul hψs, hψc.mul_left, ?_⟩
  exact tsupport_mul_subset_right.trans hψsupp

theorem IsSmoothCompactSupportInterior.isSmoothCompactSupportOn {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportInterior (n := n) φ) :
    IsSmoothCompactSupportOn (n := n) ((𝓡∂ (n + 1)).interior M) φ := by
  rwa [IsSmoothCompactSupportInterior] at hφ

theorem IsSmoothCompactSupportInterior.isSmoothCompactSupport {φ : M → ℝ}
    (hφ : IsSmoothCompactSupportInterior (n := n) φ) :
    IsSmoothCompactSupport (n := n) φ :=
  hφ.isSmoothCompactSupportOn.isSmoothCompactSupport

theorem IsSmoothVanishingNear.zero (K : Set M) :
    IsSmoothVanishingNear (n := n) K (0 : M → ℝ) :=
  isSmoothVanishingNear_iff.mpr ⟨contMDiff_const, univ, isOpen_univ, subset_univ K, fun _ _ ↦ rfl⟩

theorem IsSmoothVanishingNear.add {K : Set M} {φ ψ : M → ℝ}
    (hφ : IsSmoothVanishingNear (n := n) K φ) (hψ : IsSmoothVanishingNear (n := n) K ψ) :
    IsSmoothVanishingNear (n := n) K (φ + ψ) := by
  rcases isSmoothVanishingNear_iff.mp hφ with ⟨hφs, U₁, hU₁o, hKU₁, hU₁0⟩
  rcases isSmoothVanishingNear_iff.mp hψ with ⟨hψs, U₂, hU₂o, hKU₂, hU₂0⟩
  refine isSmoothVanishingNear_iff.mpr
    ⟨hφs.add hψs, U₁ ∩ U₂, hU₁o.inter hU₂o, subset_inter hKU₁ hKU₂, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  simp [hU₁0 x hx1, hU₂0 x hx2]

theorem IsSmoothVanishingNear.smul {K : Set M} {φ : M → ℝ} (c : ℝ)
    (hφ : IsSmoothVanishingNear (n := n) K φ) :
    IsSmoothVanishingNear (n := n) K (c • φ) := by
  rcases isSmoothVanishingNear_iff.mp hφ with ⟨hφs, U, hUo, hKU, hU0⟩
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (c • φ) := by
    change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ((fun _ : M ↦ c) * φ)
    exact contMDiff_const.mul hφs
  refine isSmoothVanishingNear_iff.mpr ⟨hsm, U, hUo, hKU, fun x hx ↦ ?_⟩
  simp [hU0 x hx]

theorem IsSmoothVanishingNear.neg {K : Set M} {φ : M → ℝ}
    (hφ : IsSmoothVanishingNear (n := n) K φ) :
    IsSmoothVanishingNear (n := n) K (-φ) := by
  simpa only [neg_one_smul] using hφ.smul (-1)

theorem IsSmoothVanishingNear.sub {K : Set M} {φ ψ : M → ℝ}
    (hφ : IsSmoothVanishingNear (n := n) K φ) (hψ : IsSmoothVanishingNear (n := n) K ψ) :
    IsSmoothVanishingNear (n := n) K (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

theorem IsSmoothVanishingNear.mul_left {K : Set M} {φ : M → ℝ}
    (hφ : IsSmoothVanishingNear (n := n) K φ) {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ) :
    IsSmoothVanishingNear (n := n) K (φ * ψ) := by
  rcases isSmoothVanishingNear_iff.mp hφ with ⟨hφs, U, hUo, hKU, hU0⟩
  refine isSmoothVanishingNear_iff.mpr ⟨hφs.mul hψ, U, hUo, hKU, fun x hx ↦ ?_⟩
  simp [hU0 x hx]

theorem IsSmoothVanishingNear.mul_right {K : Set M} {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ) {ψ : M → ℝ}
    (hψ : IsSmoothVanishingNear (n := n) K ψ) :
    IsSmoothVanishingNear (n := n) K (φ * ψ) := by
  rcases isSmoothVanishingNear_iff.mp hψ with ⟨hψs, U, hUo, hKU, hU0⟩
  refine isSmoothVanishingNear_iff.mpr ⟨hφ.mul hψs, U, hUo, hKU, fun x hx ↦ ?_⟩
  simp [hU0 x hx]

end SmoothClasses

/-! ### 3. Domain and Local Sobolev Spaces `W_p^1(U)`, `W_{p, loc}^1(U)`, and Zero-Trace Spaces -/

section SobolevDefs

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Elementary convexity bound `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` for `a, b, p ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p :=
          Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
            (Real.rpow_nonneg zero_le_two p)
  · calc (a + b) ^ p ≤ (2 * a) ^ p :=
          Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
            (Real.rpow_nonneg zero_le_two p)

/-- If a sequence of `C^1` functions `φ_k` has `∫ ‖∇φ_k - g‖^p dμ → 0` (`p > 0`), then the
trivialized vector field `globalBorelFrame · (g ·)` is `AEStronglyMeasurable` with respect to
`μ`. -/
theorem aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient {p : ℝ} (hp : 0 < p)
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {μ : Measure M}
    {φ : ℕ → M → ℝ} (hφ : ∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (φ k))
    (hint : ∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) μ)
    (hconv : Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂μ) atTop (𝓝 0)) :
    AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x)) μ := by
  have hex : ∀ j : ℕ, ∃ k : ℕ,
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂μ < (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hconv ((1 / 2) ^ j) hpos
    refine ⟨k, ?_⟩
    have hnn : 0 ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hk k le_rfl
  choose ψ hψ using hex
  let F (j : ℕ) (x : M) : EuclideanSpace ℝ (Fin (n + 1)) :=
    globalBorelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (φ (ψ j)) x)
  let G (x : M) : EuclideanSpace ℝ (Fin (n + 1)) :=
    globalBorelFrame (n := n) (M := M) x (g x)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    aestronglyMeasurable_globalBorelFrame_mgradient (hφ (ψ j)) μ
  have hnorm_eq (j : ℕ) (x : M) :
      ‖F j x - G x‖ ^ p = ‖mgradient (𝓡∂ (n + 1)) (φ (ψ j)) x - g x‖ ^ p := by
    simp only [F, G, ← map_sub, LinearIsometryEquiv.norm_map]
  have hterm_meas (j : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖F j x - G x‖ ^ p)) μ := by
    simp_rw [hnorm_eq j]
    exact (hint (ψ j)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint_lt (j : ℕ) :
      ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    simp_rw [hnorm_eq j]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint (ψ j))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (hψ j).le
  have hsum_lt_top : ∫⁻ x, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ < ⊤ := by
    rw [lintegral_tsum hterm_meas]
    calc ∑' j, ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂μ
        ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
          CompleteLattice.summable.tsum_le_tsum hlint_lt CompleteLattice.summable
      _ = ∑' j : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ j := by
          congr 1; ext j; exact ENNReal.ofReal_pow (by positivity) j
      _ = (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_of_lt (by norm_num)
  have hae_fin : ∀ᵐ x ∂μ, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ≠ ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hterm_meas) hsum_lt_top.ne |>.mono fun _ hx ↦ hx.ne
  have hae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 (G x)) := by
    filter_upwards [hae_fin] with x hx
    have h0 : Tendsto (fun j ↦ ENNReal.ofReal (‖F j x - G x‖ ^ p)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
    have hreal : Tendsto (fun j ↦ ‖F j x - G x‖ ^ p) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
      refine h1.congr fun j ↦ ?_
      simp [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)]
    have hnorm0 : Tendsto (fun j ↦ ‖F j x - G x‖) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity))
      have h2 := hcont.tendsto.comp hreal
      rw [Real.zero_rpow (by positivity)] at h2
      refine h2.congr fun j ↦ ?_
      simp only [Function.comp_apply, one_div]
      exact Real.rpow_rpow_inv (norm_nonneg _) hp.ne'
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  exact aestronglyMeasurable_of_tendsto_ae atTop hF_meas hae_tendsto

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem mgradient_zero_apply (x : M) :
    mgradient (𝓡∂ (n + 1)) (0 : M → ℝ) x = 0 := by
  change mgradient (𝓡∂ (n + 1)) (fun _ : M ↦ (0 : ℝ)) x = 0
  rw [mgradient_const]; rfl

theorem tendsto_add_mgradient_pair {p : ℝ} (hp : 0 < p) {μ : Measure M}
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu₁_lp : MemLp u₁ (ENNReal.ofReal p) μ)
    (hu₂_lp : MemLp u₂ (ENNReal.ofReal p) μ)
    (hg₁_lp : MemLp (fun x ↦ ‖g₁ x‖) (ENNReal.ofReal p) μ)
    (hg₂_lp : MemLp (fun x ↦ ‖g₂ x‖) (ENNReal.ofReal p) μ)
    {φ₁ φ₂ : ℕ → M → ℝ}
    (hφ₁ : ∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ₁ k))
    (hφ₂ : ∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ₂ k))
    (hint_u₁ : ∀ k, Integrable (fun x ↦ |φ₁ k x - u₁ x| ^ p) μ)
    (hint_u₂ : ∀ k, Integrable (fun x ↦ |φ₂ k x - u₂ x| ^ p) μ)
    (hint_g₁ : ∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p) μ)
    (hint_g₂ : ∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p) μ)
    (hconv_u₁ : Tendsto (fun k ↦ ∫ x, |φ₁ k x - u₁ x| ^ p ∂μ) atTop (𝓝 0))
    (hconv_u₂ : Tendsto (fun k ↦ ∫ x, |φ₂ k x - u₂ x| ^ p ∂μ) atTop (𝓝 0))
    (hconv_g₁ : Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p ∂μ)
      atTop (𝓝 0))
    (hconv_g₂ : Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p ∂μ)
      atTop (𝓝 0)) :
    MemLp (u₁ + u₂) (ENNReal.ofReal p) μ ∧
      MemLp (fun x ↦ ‖(g₁ + g₂) x‖) (ENNReal.ofReal p) μ ∧
      (∀ k, Integrable (fun x ↦ |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p) μ) ∧
      (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p) μ) ∧
      Tendsto (fun k ↦ ∫ x, |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p ∂μ)
        atTop (𝓝 0) := by
  have hG₁ := aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient hp
    (fun k ↦ (hφ₁ k).of_le (by decide)) hint_g₁ hconv_g₁
  have hG₂ := aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient hp
    (fun k ↦ (hφ₂ k).of_le (by decide)) hint_g₂ hconv_g₂
  have hgnorm_meas : AEStronglyMeasurable (fun x ↦ ‖(g₁ + g₂) x‖) μ := by
    have heq : (fun x ↦ ‖(g₁ + g₂) x‖) =
        fun x ↦ ‖globalBorelFrame (n := n) (M := M) x (g₁ x) +
          globalBorelFrame (n := n) (M := M) x (g₂ x)‖ := by
      ext x; simp [← map_add]
    rw [heq]
    exact (hG₁.add hG₂).norm
  have hgnorm_lp : MemLp (fun x ↦ ‖(g₁ + g₂) x‖) (ENNReal.ofReal p) μ := by
    refine (hg₁_lp.add hg₂_lp).of_le hgnorm_meas (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le (g₁ x) (g₂ x)
  have hu_bound (k : ℕ) (x : M) :
      |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p ≤
        2 ^ p * (|φ₁ k x - u₁ x| ^ p + |φ₂ k x - u₂ x| ^ p) := by
    have heq : (φ₁ k + φ₂ k) x - (u₁ + u₂) x = (φ₁ k x - u₁ x) + (φ₂ k x - u₂ x) := by
      simp [Pi.add_apply]; ring
    have htri : |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ≤ |φ₁ k x - u₁ x| + |φ₂ k x - u₂ x| := by
      rw [heq]; exact abs_add_le _ _
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le)
  have hg_bound (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p ≤
        2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p +
          ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p) := by
    have hmd₁ := ((hφ₁ k).of_le (by decide)).mdifferentiable one_ne_zero
    have hmd₂ := ((hφ₂ k).of_le (by decide)).mdifferentiable one_ne_zero
    rw [mgradient_add hmd₁ hmd₂]
    have htri : ‖(mgradient (𝓡∂ (n + 1)) (φ₁ k) + mgradient (𝓡∂ (n + 1)) (φ₂ k)) x -
        (g₁ + g₂) x‖ ≤
        ‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ +
          ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ := by
      have heq : (mgradient (𝓡∂ (n + 1)) (φ₁ k) + mgradient (𝓡∂ (n + 1)) (φ₂ k)) x -
          (g₁ + g₂) x =
          (mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x) +
            (mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x) := by
        simp [Pi.add_apply]; abel
      rw [heq]; exact norm_add_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le)
  have hint_u_sum (k : ℕ) :
      Integrable (fun x ↦ |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p) μ := by
    have hdom : Integrable
        (fun x ↦ 2 ^ p * (|φ₁ k x - u₁ x| ^ p + |φ₂ k x - u₂ x| ^ p)) μ :=
      ((hint_u₁ k).add (hint_u₂ k)).const_mul (2 ^ p)
    have hφ_meas : AEStronglyMeasurable (φ₁ k + φ₂ k) μ :=
      ((hφ₁ k).continuous.add (hφ₂ k).continuous).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x ↦ |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p) μ := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
      exact hcont.comp_aestronglyMeasurable (hφ_meas.sub (hu₁_lp.aestronglyMeasurable.add
        hu₂_lp.aestronglyMeasurable))
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hu_bound k x
  have hint_g_sum (k : ℕ) :
      Integrable
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p) μ := by
    have hdom : Integrable
        (fun x ↦ 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p +
          ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p)) μ :=
      ((hint_g₁ k).add (hint_g₂ k)).const_mul (2 ^ p)
    have hΦφ : AEStronglyMeasurable
        (fun x ↦ globalBorelFrame (n := n) (M := M) x
          (mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x)) μ :=
      aestronglyMeasurable_globalBorelFrame_mgradient
        (((hφ₁ k).add (hφ₂ k)).of_le (by decide)) μ
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p) μ := by
      have heq : (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p) =
          fun x ↦ ‖globalBorelFrame (n := n) (M := M) x
            (mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x) -
            (globalBorelFrame (n := n) (M := M) x (g₁ x) +
              globalBorelFrame (n := n) (M := M) x (g₂ x))‖ ^ p := by
        ext x; simp [← map_add, ← map_sub]
      rw [heq]
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖v‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
      exact hcont.comp_aestronglyMeasurable (hΦφ.sub (hG₁.add hG₂))
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hg_bound k x
  refine ⟨hu₁_lp.add hu₂_lp, hgnorm_lp, hint_u_sum, hint_g_sum, ?_, ?_⟩
  · have hlim : Tendsto
        (fun k ↦ 2 ^ p * ((∫ x, |φ₁ k x - u₁ x| ^ p ∂μ) +
          ∫ x, |φ₂ k x - u₂ x| ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using (hconv_u₁.add hconv_u₂).const_mul (2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun k ↦ ?_)
    calc ∫ x, |(φ₁ k + φ₂ k) x - (u₁ + u₂) x| ^ p ∂μ
        ≤ ∫ x, 2 ^ p * (|φ₁ k x - u₁ x| ^ p + |φ₂ k x - u₂ x| ^ p) ∂μ :=
          integral_mono (hint_u_sum k) (((hint_u₁ k).add (hint_u₂ k)).const_mul (2 ^ p))
            (hu_bound k)
      _ = 2 ^ p * ((∫ x, |φ₁ k x - u₁ x| ^ p ∂μ) +
            ∫ x, |φ₂ k x - u₂ x| ^ p ∂μ) := by
          rw [integral_const_mul, integral_add (hint_u₁ k) (hint_u₂ k)]
  · have hlim : Tendsto
        (fun k ↦ 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p ∂μ) +
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using (hconv_g₁.add hconv_g₂).const_mul (2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (fun k ↦ ?_)
    calc ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₁ k + φ₂ k) x - (g₁ + g₂) x‖ ^ p ∂μ
        ≤ ∫ x, 2 ^ p * (‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p +
            ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p) ∂μ :=
          integral_mono (hint_g_sum k) (((hint_g₁ k).add (hint_g₂ k)).const_mul (2 ^ p))
            (hg_bound k)
      _ = 2 ^ p * ((∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₁ k) x - g₁ x‖ ^ p ∂μ) +
            ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ₂ k) x - g₂ x‖ ^ p ∂μ) := by
          rw [integral_const_mul, integral_add (hint_g₁ k) (hint_g₂ k)]

/-- `HasWeakMGradientOn p U u g` asserts that `(u, g)` belongs to the Sobolev space `W_p^1(U)` on
a subset `U ⊆ M`: `u ∈ L^p(U, dV)`, `‖g‖ ∈ L^p(U, dV)`, and `(u, g)` lies in the `L^p(U) × L^p(U)`
closure of smooth functions `φ_k ∈ C^∞(M)`. -/
def HasWeakMGradientOn (p : ℝ) (U : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
    ∃ φ : ℕ → M → ℝ,
      (∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)

theorem hasWeakMGradientOn_def (p : ℝ) (U : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasWeakMGradientOn p U u g ↔
      MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
          ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k)) ∧
          (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [HasWeakMGradientOn]

@[simp, grind =]
theorem hasWeakMGradientOn_iff {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasWeakMGradientOn p U u g ↔
      MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
          ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (φ k)) ∧
          (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [HasWeakMGradientOn]

theorem HasWeakMGradientOn.memLp_u {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientOn p U u g) :
    MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) :=
  (hasWeakMGradientOn_iff.mp h).1

theorem HasWeakMGradientOn.memLp_norm_g {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientOn p U u g) :
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) :=
  (hasWeakMGradientOn_iff.mp h).2.1

theorem HasWeakMGradientOn.integrableOn_rpow {p : ℝ} (hp : 0 < p) {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientOn p U u g) :
    IntegrableOn (fun x ↦ |u x| ^ p) U (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    h.memLp_u.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

theorem HasWeakMGradientOn.integrableOn_norm_rpow {p : ℝ} (hp : 0 < p) {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientOn p U u g) :
    IntegrableOn (fun x ↦ ‖g x‖ ^ p) U (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint := h.memLp_norm_g.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  exact hint.congr (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg (g x))])

theorem HasWeakMGradientOn.aestronglyMeasurable_globalBorelFrame {p : ℝ} (hp : 0 < p)
    {U : Set M} {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientOn p U u g) :
    AEStronglyMeasurable
      (fun x ↦ globalBorelFrame (n := n) (M := M) x (g x))
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) := by
  rcases hasWeakMGradientOn_iff.mp h with ⟨_, _, φ, hφ, _, hint_g, _, hconv_g⟩
  exact aestronglyMeasurable_globalBorelFrame_of_tendsto_mgradient hp
    (fun k ↦ (hφ k).of_le (by decide)) hint_g hconv_g

theorem HasWeakMGradientOn.zero (p : ℝ) (hp : 0 < p) (U : Set M) :
    HasWeakMGradientOn (n := n) (M := M) p U 0 0 := by
  have hzero_g : MemLp (fun x : M ↦ ‖(0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) x‖)
      (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) :=
    (MemLp.zero : MemLp (0 : M → ℝ) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U)).ae_eq
      (Eventually.of_forall fun _ ↦ norm_zero.symm)
  refine hasWeakMGradientOn_iff.mpr ⟨MemLp.zero, hzero_g, fun _ ↦ 0, fun _ ↦ contMDiff_const,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [mgradient_zero_apply, Real.zero_rpow hp.ne']

theorem HasWeakMGradientOn.congr_ae {p : ℝ} {U : Set M} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientOn p U u g)
    (hu : u =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U, g x = g' x) :
    HasWeakMGradientOn p U u' g' := by
  rcases hasWeakMGradientOn_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  have hgnorm : (fun x ↦ ‖g x‖) =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U]
      fun x ↦ ‖g' x‖ := hg.mono fun x hx ↦ by dsimp only; rw [hx]
  have hu_diff (k : ℕ) :
      (fun x ↦ |φ k x - u x| ^ p) =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U]
        fun x ↦ |φ k x - u' x| ^ p :=
    hu.mono fun x hx ↦ by dsimp only; rw [hx]
  have hg_diff (k : ℕ) :
      (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) =ᵐ[
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U]
        fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g' x‖ ^ p :=
    hg.mono fun x hx ↦ by dsimp only; rw [hx]
  refine hasWeakMGradientOn_iff.mpr ⟨hu_lp.ae_eq hu, hg_lp.ae_eq hgnorm, φ, hφ,
    fun k ↦ (hint_u k).congr (hu_diff k), fun k ↦ (hint_g k).congr (hg_diff k), ?_, ?_⟩
  · exact hconv_u.congr fun k ↦ integral_congr_ae (hu_diff k)
  · exact hconv_g.congr fun k ↦ integral_congr_ae (hg_diff k)

theorem HasWeakMGradientOn.mono {p : ℝ} {U₁ U₂ : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientOn p U₂ u g) (hU : U₁ ⊆ U₂) :
    HasWeakMGradientOn p U₁ u g := by
  rcases hasWeakMGradientOn_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  refine hasWeakMGradientOn_iff.mpr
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

theorem HasWeakMGradientOn.smul {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (h : HasWeakMGradientOn p U u g) :
    HasWeakMGradientOn p U (c • u) (c • g) := by
  rcases hasWeakMGradientOn_iff.mp h with ⟨hu_lp, hg_lp, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hgnorm_lp : MemLp (fun x ↦ ‖(c • g) x‖) (ENNReal.ofReal p) (dV.restrict U) := by
    have h1 : MemLp (fun x ↦ |c| * ‖g x‖) (ENNReal.ofReal p) (dV.restrict U) :=
      hg_lp.const_mul |c|
    exact h1.ae_eq (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hu_eq (k : ℕ) (x : M) :
      |(c • φ k) x - (c • u) x| ^ p = |c| ^ p * |φ k x - u x| ^ p := by
    change |c * φ k x - c * u x| ^ p = |c| ^ p * |φ k x - u x| ^ p
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have hg_eq (k : ℕ) (x : M) :
      ‖mgradient (𝓡∂ (n + 1)) (c • φ k) x - (c • g) x‖ ^ p =
        |c| ^ p * ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p := by
    rw [mgradient_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  have hsm (k : ℕ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (c • φ k) := by
    change ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ((fun _ : M ↦ c) * φ k)
    exact contMDiff_const.mul (hφ k)
  refine hasWeakMGradientOn_iff.mpr
    ⟨hu_lp.const_smul c, hgnorm_lp, fun k ↦ c • φ k, hsm,
      fun k ↦ by simp_rw [hu_eq k]; exact (hint_u k).const_mul (|c| ^ p),
      fun k ↦ by simp_rw [hg_eq k]; exact (hint_g k).const_mul (|c| ^ p),
      ?_, ?_⟩
  · simp_rw [hu_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_u.const_mul (|c| ^ p)
  · simp_rw [hg_eq, integral_const_mul]
    simpa only [mul_zero] using hconv_g.const_mul (|c| ^ p)

theorem HasWeakMGradientOn.neg {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientOn p U u g) :
    HasWeakMGradientOn p U (-u) (-g) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem HasWeakMGradientOn.add {p : ℝ} (hp : 0 < p) {U : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientOn p U u₁ g₁) (h₂ : HasWeakMGradientOn p U u₂ g₂) :
    HasWeakMGradientOn p U (u₁ + u₂) (g₁ + g₂) := by
  rcases hasWeakMGradientOn_iff.mp h₁ with
    ⟨hu₁_lp, hg₁_lp, φ₁, hφ₁, hint_u₁, hint_g₁, hconv_u₁, hconv_g₁⟩
  rcases hasWeakMGradientOn_iff.mp h₂ with
    ⟨hu₂_lp, hg₂_lp, φ₂, hφ₂, hint_u₂, hint_g₂, hconv_u₂, hconv_g₂⟩
  obtain ⟨hu, hg, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    tendsto_add_mgradient_pair hp hu₁_lp hu₂_lp hg₁_lp hg₂_lp hφ₁ hφ₂
      hint_u₁ hint_u₂ hint_g₁ hint_g₂ hconv_u₁ hconv_u₂ hconv_g₁ hconv_g₂
  exact hasWeakMGradientOn_iff.mpr
    ⟨hu, hg, fun k ↦ φ₁ k + φ₂ k, fun k ↦ (hφ₁ k).add (hφ₂ k), hint_u, hint_g, hconv_u, hconv_g⟩

theorem HasWeakMGradientOn.sub {p : ℝ} (hp : 0 < p) {U : Set M} {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientOn p U u₁ g₁) (h₂ : HasWeakMGradientOn p U u₂ g₂) :
    HasWeakMGradientOn p U (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hp h₂.neg

/-- Any smooth function `u ∈ C^∞(M)` with `u ∈ L^p(U)` and `‖∇u‖ ∈ L^p(U)` belongs to `W_p^1(U)`. -/
theorem HasWeakMGradientOn.of_contMDiff {p : ℝ} (hp : 0 < p) {U : Set M} {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u)
    (hu_lp : MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U))
    (hg_lp : MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U)) :
    HasWeakMGradientOn p U u (mgradient (𝓡∂ (n + 1)) u) := by
  refine hasWeakMGradientOn_iff.mpr ⟨hu_lp, hg_lp, fun _ ↦ u, fun _ ↦ hu,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']

/-- On any subset `U` with compact closure, every smooth function `u ∈ C^∞(M)` belongs to
`W_p^1(U)`. -/
theorem HasWeakMGradientOn.of_contMDiff_of_isCompact_closure {p : ℝ} (hp : 0 < p)
    {U : Set M} (hU : IsCompact (closure U)) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u) :
    HasWeakMGradientOn p U u (mgradient (𝓡∂ (n + 1)) u) := by
  have : IsFiniteMeasure ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict (closure U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  obtain ⟨Cu, hCu⟩ := hU.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hu_cl : MemLp u (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict (closure U)) :=
    MemLp.of_bound hu.continuous.aestronglyMeasurable Cu
      ((ae_restrict_iff' isClosed_closure.measurableSet).mpr (Eventually.of_forall hCu))
  have hg_cont : Continuous (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) :=
    continuous_norm_mgradient (hu.of_le (by decide))
  obtain ⟨Cg, hCg⟩ := hU.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_cl : MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict (closure U)) :=
    MemLp.of_bound hg_cont.aestronglyMeasurable Cg
      ((ae_restrict_iff' isClosed_closure.measurableSet).mpr (Eventually.of_forall hCg))
  exact (HasWeakMGradientOn.of_contMDiff hp hu hu_cl hg_cl).mono subset_closure

/-- `HasWeakMGradientLocOn p U u g` asserts that `(u, g) ∈ W_{p, loc}^1(U)`: for every open set
`V ⊆ M` with compact closure, `(u, g) ∈ W_p^1(V ∩ U)`. -/
def HasWeakMGradientLocOn (p : ℝ) (U : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p (V ∩ U) u g

theorem hasWeakMGradientLocOn_def (p : ℝ) (U : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasWeakMGradientLocOn p U u g ↔
      ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p (V ∩ U) u g := by
  rw [HasWeakMGradientLocOn]

@[simp, grind =]
theorem hasWeakMGradientLocOn_iff {p : ℝ} {U : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasWeakMGradientLocOn p U u g ↔
      ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p (V ∩ U) u g := by
  rw [HasWeakMGradientLocOn]

/-- `HasWeakMGradientLoc p u g` asserts that `(u, g) ∈ W_{p, loc}^1(M)`: for every open set
`V ⊆ M` with compact closure, `(u, g) ∈ W_p^1(V)`. -/
def HasWeakMGradientLoc (p : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p V u g

theorem hasWeakMGradientLoc_def (p : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasWeakMGradientLoc p u g ↔
      ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p V u g := by
  rw [HasWeakMGradientLoc]

@[simp, grind =]
theorem hasWeakMGradientLoc_iff {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasWeakMGradientLoc p u g ↔
      ∀ V : Set M, IsOpen V → IsCompact (closure V) → HasWeakMGradientOn p V u g := by
  rw [HasWeakMGradientLoc]

theorem hasWeakMGradientLocOn_univ_iff {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasWeakMGradientLocOn p univ u g ↔ HasWeakMGradientLoc p u g := by
  simp [HasWeakMGradientLocOn, HasWeakMGradientLoc]

theorem HasWeakMGradientLoc.of_contMDiff {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u) :
    HasWeakMGradientLoc p u (mgradient (𝓡∂ (n + 1)) u) :=
  hasWeakMGradientLoc_iff.mpr fun _ _ hVc ↦
    HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp hVc hu

theorem HasWeakMGradientLoc.zero (p : ℝ) (hp : 0 < p) :
    HasWeakMGradientLoc (n := n) (M := M) p 0 0 :=
  hasWeakMGradientLoc_iff.mpr fun V _ _ ↦ HasWeakMGradientOn.zero p hp V

theorem HasWeakMGradientLoc.congr_ae {p : ℝ} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientLoc p u g)
    (hu : u =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M), g x = g' x) :
    HasWeakMGradientLoc p u' g' :=
  hasWeakMGradientLoc_iff.mpr fun V hVo hVc ↦
    (hasWeakMGradientLoc_iff.mp h V hVo hVc).congr_ae (ae_restrict_of_ae hu) (ae_restrict_of_ae hg)

theorem HasWeakMGradientLoc.smul {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (c : ℝ)
    (h : HasWeakMGradientLoc p u g) :
    HasWeakMGradientLoc p (c • u) (c • g) :=
  hasWeakMGradientLoc_iff.mpr fun V hVo hVc ↦
    (hasWeakMGradientLoc_iff.mp h V hVo hVc).smul c

theorem HasWeakMGradientLoc.neg {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : HasWeakMGradientLoc p u g) :
    HasWeakMGradientLoc p (-u) (-g) :=
  hasWeakMGradientLoc_iff.mpr fun V hVo hVc ↦
    (hasWeakMGradientLoc_iff.mp h V hVo hVc).neg

theorem HasWeakMGradientLoc.add {p : ℝ} (hp : 0 < p) {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientLoc p u₁ g₁) (h₂ : HasWeakMGradientLoc p u₂ g₂) :
    HasWeakMGradientLoc p (u₁ + u₂) (g₁ + g₂) :=
  hasWeakMGradientLoc_iff.mpr fun V hVo hVc ↦
    (hasWeakMGradientLoc_iff.mp h₁ V hVo hVc).add hp
      (hasWeakMGradientLoc_iff.mp h₂ V hVo hVc)

theorem HasWeakMGradientLoc.sub {p : ℝ} (hp : 0 < p) {u₁ u₂ : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientLoc p u₁ g₁) (h₂ : HasWeakMGradientLoc p u₂ g₂) :
    HasWeakMGradientLoc p (u₁ - u₂) (g₁ - g₂) :=
  hasWeakMGradientLoc_iff.mpr fun V hVo hVc ↦
    (hasWeakMGradientLoc_iff.mp h₁ V hVo hVc).sub hp
      (hasWeakMGradientLoc_iff.mp h₂ V hVo hVc)

/-- `MemW1pZeroRel p U K u g` asserts that `(u, g) ∈ W̊_p^1(U, K)` lies in the closure of
`C_0^∞(M, K) ∩ W_p^1(U)` in `W_p^1(U)`. -/
def MemW1pZeroRel (p : ℝ) (U K : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
    ∃ φ : ℕ → M → ℝ,
      (∀ k, IsSmoothVanishingNear (n := n) K (φ k)) ∧
      (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)

theorem memW1pZeroRel_def (p : ℝ) (U K : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    MemW1pZeroRel p U K u g ↔
      MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
          ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, IsSmoothVanishingNear (n := n) K (φ k)) ∧
          (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [MemW1pZeroRel]

@[simp, grind =]
theorem memW1pZeroRel_iff {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    MemW1pZeroRel p U K u g ↔
      MemLp u (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p)
          ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, IsSmoothVanishingNear (n := n) K (φ k)) ∧
          (∀ k, IntegrableOn (fun x ↦ |φ k x - u x| ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p) U
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x in U, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x in U, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [MemW1pZeroRel]

theorem MemW1pZeroRel.hasWeakMGradientOn {p : ℝ} {U K : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroRel p U K u g) :
    HasWeakMGradientOn p U u g := by
  rcases memW1pZeroRel_iff.mp h with ⟨hu, hg, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  exact hasWeakMGradientOn_iff.mpr
    ⟨hu, hg, φ, fun k ↦ (isSmoothVanishingNear_iff.mp (hφ k)).1, hint_u, hint_g, hconv_u, hconv_g⟩

/-- `EqOnCompactTrace p K φ gφ ψ gψ` formalizes the trace equality `φ|_K = ψ` on a compact set
`K ⊆ M` (Equation (1.4)): there exists an open set `U ⊆ M` containing `K` such that
`φ - ψ ∈ W̊_p^1(U, K)`. -/
def EqOnCompactTrace (p : ℝ) (K : Set M) (φ : M → ℝ)
    (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ MemW1pZeroRel p U K (φ - ψ) (gφ - gψ)

theorem eqOnCompactTrace_def (p : ℝ) (K : Set M) (φ : M → ℝ)
    (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    EqOnCompactTrace p K φ gφ ψ gψ ↔
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ MemW1pZeroRel p U K (φ - ψ) (gφ - gψ) := by
  rw [EqOnCompactTrace]

@[simp, grind =]
theorem eqOnCompactTrace_iff {p : ℝ} {K : Set M} {φ : M → ℝ}
    {gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {ψ : M → ℝ}
    {gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    EqOnCompactTrace p K φ gφ ψ gψ ↔
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ MemW1pZeroRel p U K (φ - ψ) (gφ - gψ) := by
  rw [EqOnCompactTrace]

/-- `MemW1pZeroOn p Ω u g` asserts that `(u, g) ∈ W̊_p^1(Ω)` (extended by zero outside `Ω`) lies in
the closure of `C_0^∞(Ω)` in `W_p^1(M)`. -/
def MemW1pZeroOn (p : ℝ) (Ω : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
    ∃ φ : ℕ → M → ℝ,
      (∀ k, IsSmoothCompactSupportOn (n := n) Ω (φ k)) ∧
      (∀ k, Integrable (fun x ↦ |φ k x - u x| ^ p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
      Tendsto (fun k ↦ ∫ x, |φ k x - u x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0)

theorem memW1pZeroOn_def (p : ℝ) (Ω : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    MemW1pZeroOn p Ω u g ↔
      MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, IsSmoothCompactSupportOn (n := n) Ω (φ k)) ∧
          (∀ k, Integrable (fun x ↦ |φ k x - u x| ^ p)
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p)
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [MemW1pZeroOn]

@[simp, grind =]
theorem memW1pZeroOn_iff {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    MemW1pZeroOn p Ω u g ↔
      MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ∧
        ∃ φ : ℕ → M → ℝ,
          (∀ k, IsSmoothCompactSupportOn (n := n) Ω (φ k)) ∧
          (∀ k, Integrable (fun x ↦ |φ k x - u x| ^ p)
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          (∀ k, Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p)
            (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) ∧
          Tendsto (fun k ↦ ∫ x, |φ k x - u x| ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (φ k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) := by
  rw [MemW1pZeroOn]

theorem MemW1pZeroOn.memLp_u {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) :
    MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (memW1pZeroOn_iff.mp h).1

theorem MemW1pZeroOn.memLp_norm_g {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) :
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (memW1pZeroOn_iff.mp h).2.1

theorem MemW1pZeroOn.hasWeakMGradientOn_univ {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) :
    HasWeakMGradientOn p univ u g := by
  rcases memW1pZeroOn_iff.mp h with ⟨hu, hg, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  refine hasWeakMGradientOn_iff.mpr
    ⟨by simpa using hu, by simpa using hg, φ,
      fun k ↦ (isSmoothCompactSupportOn_iff.mp (hφ k)).1,
      fun k ↦ by simpa [IntegrableOn] using hint_u k,
      fun k ↦ by simpa [IntegrableOn] using hint_g k,
      by simpa using hconv_u, by simpa using hconv_g⟩

theorem MemW1pZeroOn.hasWeakMGradientOn {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) (U : Set M) :
    HasWeakMGradientOn p U u g :=
  h.hasWeakMGradientOn_univ.mono (subset_univ U)

theorem MemW1pZeroOn.hasWeakMGradientLoc {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (h : MemW1pZeroOn p Ω u g) :
    HasWeakMGradientLoc p u g :=
  hasWeakMGradientLoc_iff.mpr fun V _ _ ↦ h.hasWeakMGradientOn V

theorem MemW1pZeroOn.mono {p : ℝ} {Ω₁ Ω₂ : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : MemW1pZeroOn p Ω₁ u g) (hΩ : Ω₁ ⊆ Ω₂) :
    MemW1pZeroOn p Ω₂ u g := by
  rcases memW1pZeroOn_iff.mp h with ⟨hu, hg, φ, hφ, hint_u, hint_g, hconv_u, hconv_g⟩
  exact memW1pZeroOn_iff.mpr
    ⟨hu, hg, φ, fun k ↦ (hφ k).mono hΩ, hint_u, hint_g, hconv_u, hconv_g⟩

/-- `MemW1pZeroInterior p u g` asserts that `(u, g) ∈ W̊_p^1(M \ ∂M)` lies in the closure of
`C_0^∞(M \ ∂M)` in `W_p^1(M \ ∂M)` (extended by zero to the measure-zero boundary `∂M`). -/
def MemW1pZeroInterior (p : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemW1pZeroOn p ((𝓡∂ (n + 1)).interior M) u g

theorem memW1pZeroInterior_def (p : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    MemW1pZeroInterior p u g ↔ MemW1pZeroOn p ((𝓡∂ (n + 1)).interior M) u g := by
  rw [MemW1pZeroInterior]

@[simp, grind =]
theorem memW1pZeroInterior_iff {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    MemW1pZeroInterior p u g ↔ MemW1pZeroOn p ((𝓡∂ (n + 1)).interior M) u g := by
  rw [MemW1pZeroInterior]

/-- `HasBoundaryTrace p u gu h gh` formalizes the Dirichlet boundary condition `u|_{∂M} = h`
(Equation (1.2)): for every `ψ ∈ C_0^∞(M)`, the product `(u - h) ψ` with its weak Leibniz gradient
belongs to `W̊_p^1(M \ ∂M)`. -/
def HasBoundaryTrace (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (h : M → ℝ)
    (gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ∀ ψ : M → ℝ, IsSmoothCompactSupport (n := n) ψ →
    MemW1pZeroInterior p (fun x ↦ (u x - h x) * ψ x)
      (fun x ↦ ψ x • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) ψ x)

theorem hasBoundaryTrace_def (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (h : M → ℝ)
    (gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasBoundaryTrace p u gu h gh ↔
      ∀ ψ : M → ℝ, IsSmoothCompactSupport (n := n) ψ →
        MemW1pZeroInterior p (fun x ↦ (u x - h x) * ψ x)
          (fun x ↦ ψ x • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) ψ x) := by
  rw [HasBoundaryTrace]

@[simp, grind =]
theorem hasBoundaryTrace_iff {p : ℝ} {u : M → ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {h : M → ℝ}
    {gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasBoundaryTrace p u gu h gh ↔
      ∀ ψ : M → ℝ, IsSmoothCompactSupport (n := n) ψ →
        MemW1pZeroInterior p (fun x ↦ (u x - h x) * ψ x)
          (fun x ↦ ψ x • (gu x - gh x) + (u x - h x) • mgradient (𝓡∂ (n + 1)) ψ x) := by
  rw [HasBoundaryTrace]

/-! ### 4. Weak `p`-Laplace Equations, Neumann Space `ℌ`, and Relative Capacity -/

/-- `IsWeakPLaplaceHarmonicInterior p u gu` asserts that `(u, gu) ∈ W_{p, loc}^1(M)` is a weak
solution of `Δ_p u = 0` in `M \ ∂M` (Equations (1.1) and (1.6)): for all `φ ∈ C_0^∞(M \ ∂M)`,
`∫_M ⟪|∇u|^{p - 2} ∇u, ∇φ⟫ dV = 0`. -/
def IsWeakPLaplaceHarmonicInterior (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupportInterior (n := n) φ →
    ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0

theorem isWeakPLaplaceHarmonicInterior_def (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    IsWeakPLaplaceHarmonicInterior p u gu ↔
      HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupportInterior (n := n) φ →
        ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 := by
  rw [IsWeakPLaplaceHarmonicInterior]

@[simp, grind =]
theorem isWeakPLaplaceHarmonicInterior_iff {p : ℝ} {u : M → ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    IsWeakPLaplaceHarmonicInterior p u gu ↔
      HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupportInterior (n := n) φ →
        ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 := by
  rw [IsWeakPLaplaceHarmonicInterior]

/-- `HasBoundedDirichletIntegral p gu` asserts that the Dirichlet integral `∫_M |∇u|^p dV < ∞` is
bounded (Equation (1.3)), formulated as `MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p) dV`. -/
def HasBoundedDirichletIntegral (p : ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)

theorem hasBoundedDirichletIntegral_def (p : ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    HasBoundedDirichletIntegral p gu ↔
      MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  rw [HasBoundedDirichletIntegral]

@[simp, grind =]
theorem hasBoundedDirichletIntegral_iff {p : ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    HasBoundedDirichletIntegral p gu ↔
      MemLp (fun x ↦ ‖gu x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  rw [HasBoundedDirichletIntegral]

/-- `IsDirichletPLaplaceSolution p h gh u gu` asserts that `(u, gu) ∈ W_{p, loc}^1(M)` solves the
Dirichlet problem (1.1)–(1.3) with boundary data `(h, gh)`: `Δ_p u = 0` weakly in `M \ ∂M`,
`u|_{∂M} = h`, and `∫_M |∇u|^p dV < ∞`. -/
def IsDirichletPLaplaceSolution (p : ℝ) (h : M → ℝ)
    (gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  IsWeakPLaplaceHarmonicInterior p u gu ∧ HasBoundaryTrace p u gu h gh ∧
    HasBoundedDirichletIntegral p gu

theorem isDirichletPLaplaceSolution_def (p : ℝ) (h : M → ℝ)
    (gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    IsDirichletPLaplaceSolution p h gh u gu ↔
      IsWeakPLaplaceHarmonicInterior p u gu ∧ HasBoundaryTrace p u gu h gh ∧
        HasBoundedDirichletIntegral p gu := by
  rw [IsDirichletPLaplaceSolution]

@[simp, grind =]
theorem isDirichletPLaplaceSolution_iff {p : ℝ} {h : M → ℝ}
    {gh : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {u : M → ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    IsDirichletPLaplaceSolution p h gh u gu ↔
      IsWeakPLaplaceHarmonicInterior p u gu ∧ HasBoundaryTrace p u gu h gh ∧
        HasBoundedDirichletIntegral p gu := by
  rw [IsDirichletPLaplaceSolution]

/-- `IsWeakPLaplaceNeumannSolution p u gu` asserts that `(u, gu) ∈ W_{p, loc}^1(M)` is a weak
solution of `Δ_p u = 0` under the homogeneous Neumann boundary condition `∂u/∂ν|_{∂M} = 0`
(Equations (1.1), (1.5), and (1.6)): for all `φ ∈ C_0^∞(M)`,
`∫_M ⟪|∇u|^{p - 2} ∇u, ∇φ⟫ dV = 0`. -/
def IsWeakPLaplaceNeumannSolution (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupport (n := n) φ →
    ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0

theorem isWeakPLaplaceNeumannSolution_def (p : ℝ) (u : M → ℝ)
    (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    IsWeakPLaplaceNeumannSolution p u gu ↔
      HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupport (n := n) φ →
        ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 := by
  rw [IsWeakPLaplaceNeumannSolution]

@[simp, grind =]
theorem isWeakPLaplaceNeumannSolution_iff {p : ℝ} {u : M → ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    IsWeakPLaplaceNeumannSolution p u gu ↔
      HasWeakMGradientLoc p u gu ∧ ∀ φ : M → ℝ, IsSmoothCompactSupport (n := n) φ →
        ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (gu x)) (mgradient (𝓡∂ (n + 1)) φ x)
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 := by
  rw [IsWeakPLaplaceNeumannSolution]

theorem IsWeakPLaplaceNeumannSolution.isWeakPLaplaceHarmonicInterior {p : ℝ} {u : M → ℝ}
    {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : IsWeakPLaplaceNeumannSolution p u gu) :
    IsWeakPLaplaceHarmonicInterior p u gu := by
  rcases isWeakPLaplaceNeumannSolution_iff.mp h with ⟨hloc, htest⟩
  exact isWeakPLaplaceHarmonicInterior_iff.mpr ⟨hloc, fun φ hφ ↦ htest φ hφ.isSmoothCompactSupport⟩

/-- `MemNeumannHarmonicSpace p w gw` asserts that `(w, gw) ∈ ℌ` is a solution of Problem (1.1),
(1.5) with bounded Dirichlet integral (1.3). -/
def MemNeumannHarmonicSpace (p : ℝ) (w : M → ℝ)
    (gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  IsWeakPLaplaceNeumannSolution p w gw ∧ HasBoundedDirichletIntegral p gw

theorem memNeumannHarmonicSpace_def (p : ℝ) (w : M → ℝ)
    (gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    MemNeumannHarmonicSpace p w gw ↔
      IsWeakPLaplaceNeumannSolution p w gw ∧ HasBoundedDirichletIntegral p gw := by
  rw [MemNeumannHarmonicSpace]

@[simp, grind =]
theorem memNeumannHarmonicSpace_iff {p : ℝ} {w : M → ℝ}
    {gw : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} :
    MemNeumannHarmonicSpace p w gw ↔
      IsWeakPLaplaceNeumannSolution p w gw ∧ HasBoundedDirichletIntegral p gw := by
  rw [MemNeumannHarmonicSpace]

/-- `compactRelCapacity p ψ gψ K Ω` is the variational `p`-capacity `cap_ψ(K, Ω)` of a compact set
`K ⊆ M` relative to an open set `Ω ⊆ M` associated with `(ψ, gψ) ∈ W_{p, loc}^1(M)`: the infimum of
`∫_Ω |∇φ|^p dV` over all `(φ, gφ) ∈ W̊_p^1(Ω)` satisfying `φ|_K = ψ`. -/
def compactRelCapacity (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (K Ω : Set M) : ℝ≥0∞ :=
  ⨅ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
    (_ : MemW1pZeroOn p Ω φ gφ) (_ : EqOnCompactTrace p K φ gφ ψ gψ),
    ENNReal.ofReal (∫ x in Ω, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))

theorem compactRelCapacity_def (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (K Ω : Set M) :
    compactRelCapacity p ψ gψ K Ω =
      ⨅ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x)
        (_ : MemW1pZeroOn p Ω φ gφ) (_ : EqOnCompactTrace p K φ gφ ψ gψ),
        ENNReal.ofReal (∫ x in Ω, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
  rw [compactRelCapacity]

/-- `relCapacity p ψ gψ E Ω` is the variational `p`-capacity `cap_ψ(E, Ω)` of an arbitrary closed
set `E ⊆ M` relative to `Ω ⊆ M`, defined as the supremum of `cap_ψ(K, Ω)` over all compact subsets
`K ⊆ E`. -/
def relCapacity (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (E Ω : Set M) : ℝ≥0∞ :=
  ⨆ (K : Set M) (_ : IsCompact K) (_ : K ⊆ E), compactRelCapacity p ψ gψ K Ω

theorem relCapacity_def (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (E Ω : Set M) :
    relCapacity p ψ gψ E Ω =
      ⨆ (K : Set M) (_ : IsCompact K) (_ : K ⊆ E), compactRelCapacity p ψ gψ K Ω := by
  rw [relCapacity]

/-- `manifoldRelCapacity p ψ gψ E` is `cap_ψ(E) = cap_ψ(E, M)`. -/
def manifoldRelCapacity (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (E : Set M) : ℝ≥0∞ :=
  relCapacity p ψ gψ E univ

theorem manifoldRelCapacity_def (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (E : Set M) :
    manifoldRelCapacity p ψ gψ E = relCapacity p ψ gψ E univ := by
  rw [manifoldRelCapacity]

@[simp, grind =]
theorem manifoldRelCapacity_apply (p : ℝ) (ψ : M → ℝ)
    (gψ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (E : Set M) :
    manifoldRelCapacity p ψ gψ E = relCapacity p ψ gψ E univ := by
  rw [manifoldRelCapacity]

end SobolevDefs

end Papers.arxiv_2302_13366
