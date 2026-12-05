module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynamicalDecomposition
public import PaperLib.Algebra.Lie.DynamicalLayers
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Exponential.Trotter
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Prod
public import TauCeti.Geometry.Lie.Subgroup.Atlas
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Subgroup.Image
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.Gluing.Basic

import TauCeti.Geometry.Manifold.RegularValue.Section

/-!
# Discrete-Time Linear Control Systems on Lie Groups: Definitions and Basic Structure

This module formalizes the foundational definitions of Section 2 of Cavalheiro, Santana, Cossich,
and Ayala, *Controllability of discrete-time linear systems on solvable Lie groups*
(`arXiv:2302.00145v6`):

* General discrete-time control systems `DiscreteControlSystem`, shift spaces `ControlSeq`,
  trajectories `traj`, the cocycle identity `traj_add`, reachable/controllable sets, and
  regular reachable sets `regularReachableAt` / `regularReachable`;
* Discrete-time linear control systems `LinearControlSystem` on connected finite-dimensional real
  Lie groups, step/trajectory homeomorphisms, compactness of exact-time reachable and controllable
  sets, integer powers `autPow` of the drift automorphism, reversed counterparts
  `LinearControlSystem.reverse`, and induced quotient systems `LinearControlSystem.quotient`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Pointwise

namespace Papers.arxiv_2302_00145

/-! ### 1. General Discrete-Time Control Systems -/

/-- A discrete-time control system `x_{k+1} = f(x_k, u_k)` on a topological state space `M` with
nonempty control range `U ⊆ V`, where each transition map `f(·, u)` (`u ∈ U`) is continuous. -/
structure DiscreteControlSystem (M : Type*) [TopologicalSpace M] {V : Type*} (U : Set V) where
  /-- The control range `U` is nonempty. -/
  nonempty_U : U.Nonempty
  /-- The state-transition map `f : M → V → M`. -/
  f : M → V → M
  /-- For each `u ∈ U`, the transition `x ↦ f x u` is continuous. -/
  continuous_f : ∀ u ∈ U, Continuous (fun x ↦ f x u)

/-- The shift space `𝒰 = ∏_{i=0}^∞ U` of admissible control sequences in `U`. -/
abbrev ControlSeq {V : Type*} (U : Set V) : Type _ := ℕ → U

/-- The time-`k` left shift `Θ_k(u)_j = u_{j + k}` on control sequences. -/
def shift {V : Type*} {U : Set V} (k : ℕ) (u : ControlSeq U) : ControlSeq U :=
  fun j ↦ u (j + k)

/-- Definitional identity for `shift`. -/
theorem shift_def {V : Type*} {U : Set V} (k : ℕ) (u : ControlSeq U) :
    shift k u = fun j ↦ u (j + k) := by
  funext j; simp [shift]

@[simp]
theorem shift_apply {V : Type*} {U : Set V} (k j : ℕ) (u : ControlSeq U) :
    shift k u j = u (j + k) := by simp [shift]

@[simp]
theorem shift_zero {V : Type*} {U : Set V} (u : ControlSeq U) :
    shift 0 u = u := by
  ext j; simp

theorem shift_add {V : Type*} {U : Set V} (k l : ℕ) (u : ControlSeq U) :
    shift k (shift l u) = shift (k + l) u := by
  ext j; simp [Nat.add_assoc]

namespace DiscreteControlSystem

variable {M : Type*} [TopologicalSpace M] {V : Type*} {U : Set V}

/-- The discrete-time trajectory `φ(k, x₀, u)` starting at `x₀` under control sequence `u`. -/
def traj (sys : DiscreteControlSystem M U) : ℕ → M → ControlSeq U → M
  | 0, x₀, _ => x₀
  | k + 1, x₀, u => sys.f (sys.traj k x₀ u) (u k).1

@[simp]
theorem traj_zero (sys : DiscreteControlSystem M U) (x₀ : M) (u : ControlSeq U) :
    sys.traj 0 x₀ u = x₀ := by simp [traj]

@[simp]
theorem traj_succ (sys : DiscreteControlSystem M U) (k : ℕ) (x₀ : M) (u : ControlSeq U) :
    sys.traj (k + 1) x₀ u = sys.f (sys.traj k x₀ u) (u k).1 := by simp [traj]

/-- For fixed time `k` and control sequence `u`, `x ↦ φ(k, x, u)` is continuous. -/
theorem continuous_traj (sys : DiscreteControlSystem M U) (k : ℕ) (u : ControlSeq U) :
    Continuous (fun x ↦ sys.traj k x u) := by
  induction k with
  | zero =>
    simp only [traj_zero]
    exact continuous_id
  | succ k ih =>
    simp only [traj_succ]
    exact (sys.continuous_f (u k).1 (u k).2).comp ih

/-- The cocycle property `φ(k + l, x, u) = φ(k, φ(l, x, u), Θ_l(u))`. -/
theorem traj_add (sys : DiscreteControlSystem M U) (k l : ℕ) (x : M) (u : ControlSeq U) :
    sys.traj (k + l) x u = sys.traj k (sys.traj l x u) (shift l u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, traj_succ, ih, traj_succ, shift_apply]

/-- The reachable set `ℛ_k(x)` from `x` at exact time `k` (`main.tex:292-295`). -/
def reachableAt (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : ControlSeq U, sys.traj k x u = y}

theorem reachableAt_def (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) :
    sys.reachableAt k x = {y | ∃ u : ControlSeq U, sys.traj k x u = y} := by simp [reachableAt]

@[simp]
theorem mem_reachableAt_iff (sys : DiscreteControlSystem M U) {k : ℕ} {x y : M} :
    y ∈ sys.reachableAt k x ↔ ∃ u : ControlSeq U, sys.traj k x u = y := by simp [reachableAt]

theorem reachableAt_eq_range (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) :
    sys.reachableAt k x = Set.range (fun u : ControlSeq U ↦ sys.traj k x u) := by
  ext y; simp [reachableAt]

/-- The controllable set `𝒞_k(x)` to `x` at exact time `k` (`main.tex:297-299`). -/
def controllableAt (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : ControlSeq U, sys.traj k y u = x}

theorem controllableAt_def (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) :
    sys.controllableAt k x = {y | ∃ u : ControlSeq U, sys.traj k y u = x} := by
  simp [controllableAt]

@[simp]
theorem mem_controllableAt_iff (sys : DiscreteControlSystem M U) {k : ℕ} {x y : M} :
    y ∈ sys.controllableAt k x ↔ ∃ u : ControlSeq U, sys.traj k y u = x := by
  simp [controllableAt]

/-- The reachable set `ℛ_{≤ k}(x) = ⋃_{1 ≤ t ≤ k} ℛ_t(x)` up to time `k` (`main.tex:300`). -/
def reachableUpTo (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) : Set M :=
  ⋃ t ∈ Set.Icc 1 k, sys.reachableAt t x

theorem reachableUpTo_def (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) :
    sys.reachableUpTo k x = ⋃ t ∈ Set.Icc 1 k, sys.reachableAt t x := by simp [reachableUpTo]

@[simp]
theorem mem_reachableUpTo_iff (sys : DiscreteControlSystem M U) {k : ℕ} {x y : M} :
    y ∈ sys.reachableUpTo k x ↔ ∃ t ∈ Set.Icc 1 k, y ∈ sys.reachableAt t x := by
  simp [reachableUpTo]

/-- The controllable set `𝒞_{≤ k}(x) = ⋃_{1 ≤ t ≤ k} 𝒞_t(x)` up to time `k`
(`main.tex:300`). -/
def controllableUpTo (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) : Set M :=
  ⋃ t ∈ Set.Icc 1 k, sys.controllableAt t x

theorem controllableUpTo_def (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) :
    sys.controllableUpTo k x = ⋃ t ∈ Set.Icc 1 k, sys.controllableAt t x := by
  simp [controllableUpTo]

@[simp]
theorem mem_controllableUpTo_iff (sys : DiscreteControlSystem M U) {k : ℕ} {x y : M} :
    y ∈ sys.controllableUpTo k x ↔ ∃ t ∈ Set.Icc 1 k, y ∈ sys.controllableAt t x := by
  simp [controllableUpTo]

/-- The positive-time reachable set `ℛ(x) = ⋃_{k ≥ 1} ℛ_k(x)` (`main.tex:300`). -/
def reachable (sys : DiscreteControlSystem M U) (x : M) : Set M :=
  ⋃ k ≥ 1, sys.reachableAt k x

theorem reachable_def (sys : DiscreteControlSystem M U) (x : M) :
    sys.reachable x = ⋃ k ≥ 1, sys.reachableAt k x := by simp [reachable]

@[simp]
theorem mem_reachable_iff (sys : DiscreteControlSystem M U) {x y : M} :
    y ∈ sys.reachable x ↔ ∃ k ≥ 1, y ∈ sys.reachableAt k x := by
  simp [reachable]

/-- The positive-time controllable set `𝒞(x) = ⋃_{k ≥ 1} 𝒞_k(x)` (`main.tex:300`). -/
def controllable (sys : DiscreteControlSystem M U) (x : M) : Set M :=
  ⋃ k ≥ 1, sys.controllableAt k x

theorem controllable_def (sys : DiscreteControlSystem M U) (x : M) :
    sys.controllable x = ⋃ k ≥ 1, sys.controllableAt k x := by simp [controllable]

@[simp]
theorem mem_controllable_iff (sys : DiscreteControlSystem M U) {x y : M} :
    y ∈ sys.controllable x ↔ ∃ k ≥ 1, y ∈ sys.controllableAt k x := by
  simp [controllable]

/-- Forward accessibility: `int ℛ(x) ≠ ∅` for every `x ∈ M` (`main.tex:303`). -/
def IsForwardAccessible (sys : DiscreteControlSystem M U) : Prop :=
  ∀ x : M, (interior (sys.reachable x)).Nonempty

theorem isForwardAccessible_def (sys : DiscreteControlSystem M U) :
    sys.IsForwardAccessible ↔ ∀ x : M, (interior (sys.reachable x)).Nonempty := Iff.rfl

/-- Backward accessibility: `int 𝒞(x) ≠ ∅` for every `x ∈ M` (`main.tex:303`). -/
def IsBackwardAccessible (sys : DiscreteControlSystem M U) : Prop :=
  ∀ x : M, (interior (sys.controllable x)).Nonempty

theorem isBackwardAccessible_def (sys : DiscreteControlSystem M U) :
    sys.IsBackwardAccessible ↔ ∀ x : M, (interior (sys.controllable x)).Nonempty := Iff.rfl

/-- Accessibility: both forward and backward accessible (`main.tex:303`). -/
def IsAccessible (sys : DiscreteControlSystem M U) : Prop :=
  sys.IsForwardAccessible ∧ sys.IsBackwardAccessible

theorem isAccessible_def (sys : DiscreteControlSystem M U) :
    sys.IsAccessible ↔ sys.IsForwardAccessible ∧ sys.IsBackwardAccessible := Iff.rfl

/-- Global controllability: `ℛ(x) = M` for every `x ∈ M`. -/
def IsControllable (sys : DiscreteControlSystem M U) : Prop :=
  ∀ x : M, sys.reachable x = Set.univ

theorem isControllable_def (sys : DiscreteControlSystem M U) :
    sys.IsControllable ↔ ∀ x : M, sys.reachable x = Set.univ := Iff.rfl

/-- Finite-horizon trajectory `G_k(x, u) = φ(k, x, u)` for a `k`-tuple of controls `u : Fin k → V`
(`main.tex:305-308`). -/
def finTraj (sys : DiscreteControlSystem M U) : (k : ℕ) → M → (Fin k → V) → M
  | 0, x₀, _ => x₀
  | k + 1, x₀, u => sys.f (sys.finTraj k x₀ (Fin.init u)) (u (Fin.last k))

@[simp]
theorem finTraj_zero (sys : DiscreteControlSystem M U) (x₀ : M) (u : Fin 0 → V) :
    sys.finTraj 0 x₀ u = x₀ := by simp [finTraj]

@[simp]
theorem finTraj_succ (sys : DiscreteControlSystem M U) (k : ℕ) (x₀ : M) (u : Fin (k + 1) → V) :
    sys.finTraj (k + 1) x₀ u = sys.f (sys.finTraj k x₀ (Fin.init u)) (u (Fin.last k)) := by
  simp [finTraj]

/-- Agreement of `finTraj k x u` with infinite-horizon `traj k x uSeq` when `(uSeq i).1 = u i`
for all `i < k`. -/
theorem finTraj_eq_traj (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) (u : Fin k → V)
    (uSeq : ControlSeq U) (hu : ∀ i : Fin k, (uSeq i.1).1 = u i) :
    sys.finTraj k x u = sys.traj k x uSeq := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlast := hu (Fin.last k)
    simp only [Fin.val_last] at hlast
    rw [finTraj_succ, traj_succ, ih (Fin.init u) (fun i ↦ hu i.castSucc), hlast]

/-- A pair `(x, u) ∈ M × (Fin k → V)` is **regular** (`main.tex:310`) if each control `u i` lies in
`interior U` and `v ↦ G_k(x, v)` is differentiable at `u` with surjective differential onto
`TangentSpace I (G_k(x, u))`. -/
def IsRegularPair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) (u : Fin k → V) : Prop :=
  (∀ i : Fin k, u i ∈ interior U) ∧
    MDifferentiableAt 𝓘(ℝ, Fin k → V) I (fun v : Fin k → V ↦ sys.finTraj k x v) u ∧
    Function.Surjective (mfderiv 𝓘(ℝ, Fin k → V) I (fun v : Fin k → V ↦ sys.finTraj k x v) u)

/-- The **regular reachable set** `ℛ̂_k(x)` at time `k` (`main.tex:310-313`). -/
def regularReachableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : Fin k → V, sys.IsRegularPair I k x u ∧ sys.finTraj k x u = y}

/-- The **regular reachable set** `ℛ̂(x) = ⋃_{k ≥ 1} ℛ̂_k(x)` (`main.tex:314`). -/
def regularReachable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (x : M) : Set M :=
  ⋃ k ≥ 1, sys.regularReachableAt I k x

theorem regularReachable_subset_reachable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (x : M) :
    sys.regularReachable I x ⊆ sys.reachable x := by
  intro y hy
  simp only [regularReachable, regularReachableAt, Set.mem_iUnion, exists_prop,
    Set.mem_ofPred_eq] at hy
  obtain ⟨k, hk1, u, ⟨hu_int, _, _⟩, rfl⟩ := hy
  rw [mem_reachable_iff]
  refine ⟨k, hk1, ?_⟩
  rw [mem_reachableAt_iff]
  let u₀ : U := ⟨sys.nonempty_U.some, sys.nonempty_U.some_mem⟩
  let uSeq : ControlSeq U := fun j ↦
    if hj : j < k then ⟨u ⟨j, hj⟩, interior_subset (hu_int ⟨j, hj⟩)⟩ else u₀
  refine ⟨uSeq, (sys.finTraj_eq_traj k x u uSeq fun i ↦ ?_).symm⟩
  simp [uSeq, i.isLt]

/-- The regular reachable set `ℛ̂_k(x)` at time `k` is open whenever `u ↦ G_k(x, u)` is `C¹` on
`(interior U)^k` (`main.tex:314`). -/
theorem isOpen_regularReachableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (k : ℕ) (x : M)
    (hdiff : ContMDiffOn 𝓘(ℝ, Fin k → V) I 1
      (fun v : Fin k → V ↦ sys.finTraj k x v) (Set.univ.pi fun _ ↦ interior U)) :
    IsOpen (sys.regularReachableAt I k x) := by
  let W : Set (Fin k → V) := Set.univ.pi fun _ ↦ interior U
  have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨u, ⟨hu_int, _, hu_surj⟩, rfl⟩
  have huW : u ∈ W := fun i _ ↦ hu_int i
  have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin k → V) I (fun v ↦ sys.finTraj k x v) u :=
    TauCeti.isRegularPoint_iff.mpr hu_surj
  obtain ⟨t, ht_open, hyt, s, hs_eq, hs_md, hfs⟩ :=
    hreg.exists_contMDiffOn_section hdiff hW_open huW le_rfl
  refine mem_nhds_iff.mpr ⟨t ∩ s ⁻¹' W, fun z hz ↦ ⟨s z, ⟨fun i ↦ hz.2 i trivial, ?_, ?_⟩,
    hfs z hz.1⟩, hs_md.continuousOn.isOpen_inter_preimage ht_open hW_open,
    ⟨hyt, by rw [Set.mem_preimage, hs_eq]; exact huW⟩⟩
  · exact (hdiff.contMDiffAt (hW_open.mem_nhds hz.2)).mdifferentiableAt (by simp)
  · have hfd_f : MDifferentiableAt 𝓘(ℝ, Fin k → V) I (fun v ↦ sys.finTraj k x v) (s z) :=
      (hdiff.contMDiffAt (hW_open.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have hfd_s : MDifferentiableAt I 𝓘(ℝ, Fin k → V) s z :=
      (hs_md.contMDiffAt (ht_open.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hev : (fun v ↦ sys.finTraj k x v) ∘ s =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem (ht_open.mem_nhds hz.1) fun w hw ↦ hfs w hw
    have hid' : mfderiv I I ((fun v ↦ sys.finTraj k x v) ∘ s) z =
        ((tangentSpaceCast I (id z) (((fun v ↦ sys.finTraj k x v) ∘ s) z) :
          TangentSpace I (id z) ≃L[ℝ]
            TangentSpace I (((fun v ↦ sys.finTraj k x v) ∘ s) z)) :
          TangentSpace I (id z) →L[ℝ]
            TangentSpace I (((fun v ↦ sys.finTraj k x v) ∘ s) z)) := by
      rw [hev.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id]
    have hcomp := (mfderiv_comp z hfd_f hfd_s).symm.trans hid'
    let castEq := tangentSpaceCast I (id z) (((fun v ↦ sys.finTraj k x v) ∘ s) z)
    intro w
    refine ⟨mfderiv I 𝓘(ℝ, Fin k → V) s z (castEq.symm w), ?_⟩
    have hw := congrArg (fun L ↦ L (castEq.symm w)) hcomp
    simpa [ContinuousLinearMap.comp_apply, castEq] using hw

/-- The regular reachable set `ℛ̂(x) = ⋃_{k ≥ 1} ℛ̂_k(x)` is open (`main.tex:314`). -/
theorem isOpen_regularReachable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : DiscreteControlSystem M U) (x : M)
    (hdiff : ∀ k ≥ 1, ContMDiffOn 𝓘(ℝ, Fin k → V) I 1
      (fun v : Fin k → V ↦ sys.finTraj k x v) (Set.univ.pi fun _ ↦ interior U)) :
    IsOpen (sys.regularReachable I x) :=
  isOpen_iUnion fun k ↦ isOpen_iUnion fun hk ↦
    sys.isOpen_regularReachableAt I k x (hdiff k hk)

end DiscreteControlSystem

/-! ### 2. Discrete-Time Linear Control Systems on Lie Groups -/

/-- A discrete-time linear control system `g_{k+1} = f(g_k, u_k) = f(1, u_k) * f₀(g_k)` on a
connected finite-dimensional real Lie group `G`, with compact control neighborhood `U ∈ 𝓝 0` and
drift automorphism `f₀ : G ≃ₜ* G` (`Definition deflincontsys`, `main.tex:318-328`). -/
structure LinearControlSystem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] (U : Set V) where
  /-- The control set `U` is compact. -/
  isCompact_U : IsCompact U
  /-- The control set `U` is a neighborhood of `0`. -/
  nhds_zero_U : U ∈ 𝓝 (0 : V)
  /-- The drift automorphism `f₀ : G ≃ₜ* G`. -/
  f₀ : G ≃ₜ* G
  /-- The transition map `f : G → V → G`. -/
  f : G → V → G
  /-- At zero control `u = 0`, `f(g, 0) = f₀(g)`. -/
  f_zero : ∀ g : G, f g 0 = f₀ g
  /-- Left-translation / linearity law `f(g, u) = f(1, u) * f₀(g)` for all `u ∈ U` and `g ∈ G`. -/
  transl : ∀ u ∈ U, ∀ g : G, f g u = f 1 u * f₀ g
  /-- Continuity of the control-to-identity map `u ↦ f(1, u)` on `U`. -/
  continuousOn_f_one : ContinuousOn (fun u ↦ f 1 u) U

namespace LinearControlSystem

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
  {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}

theorem zero_mem_U (sys : LinearControlSystem I G U) : (0 : V) ∈ U :=
  mem_of_mem_nhds sys.nhds_zero_U

theorem nonempty_U (sys : LinearControlSystem I G U) : U.Nonempty :=
  ⟨0, sys.zero_mem_U⟩

/-- The underlying `DiscreteControlSystem G U` of a linear control system. -/
def toDiscreteControlSystem (sys : LinearControlSystem I G U) : DiscreteControlSystem G U where
  nonempty_U := sys.nonempty_U
  f := sys.f
  continuous_f u hu := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have heq : (fun g ↦ sys.f g u) = fun g ↦ sys.f 1 u * sys.f₀ g :=
      funext (sys.transl u hu)
    rw [heq]
    exact continuous_const.mul sys.f₀.continuous

/-- Coercion of `LinearControlSystem` to `DiscreteControlSystem`. -/
instance : CoeOut (LinearControlSystem I G U) (DiscreteControlSystem G U) where
  coe := toDiscreteControlSystem

@[simp]
theorem toDiscreteControlSystem_f (sys : LinearControlSystem I G U) (g : G) (u : V) :
    sys.toDiscreteControlSystem.f g u = sys.f g u := by simp [toDiscreteControlSystem]

/-- Discrete-time trajectory `φ(k, g, u)` of a linear control system. -/
def traj (sys : LinearControlSystem I G U) (k : ℕ) (g : G) (u : ControlSeq U) : G :=
  sys.toDiscreteControlSystem.traj k g u

theorem traj_def (sys : LinearControlSystem I G U) (k : ℕ) (g : G) (u : ControlSeq U) :
    sys.traj k g u = sys.toDiscreteControlSystem.traj k g u := by simp [traj]

/-- Exact-time reachable set `ℛ_k(g)` of a linear control system. -/
def reachableAt (sys : LinearControlSystem I G U) (k : ℕ) (g : G) : Set G :=
  sys.toDiscreteControlSystem.reachableAt k g

theorem reachableAt_def (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.reachableAt k g = sys.toDiscreteControlSystem.reachableAt k g := by simp [reachableAt]

/-- Exact-time controllable set `𝒞_k(g)` of a linear control system. -/
def controllableAt (sys : LinearControlSystem I G U) (k : ℕ) (g : G) : Set G :=
  sys.toDiscreteControlSystem.controllableAt k g

theorem controllableAt_def (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.controllableAt k g = sys.toDiscreteControlSystem.controllableAt k g := by
  simp [controllableAt]

/-- Up-to-time-`k` reachable set `ℛ_{≤ k}(g)` of a linear control system. -/
def reachableUpTo (sys : LinearControlSystem I G U) (k : ℕ) (g : G) : Set G :=
  sys.toDiscreteControlSystem.reachableUpTo k g

theorem reachableUpTo_def (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.reachableUpTo k g = sys.toDiscreteControlSystem.reachableUpTo k g := by simp [reachableUpTo]

/-- Up-to-time-`k` controllable set `𝒞_{≤ k}(g)` of a linear control system. -/
def controllableUpTo (sys : LinearControlSystem I G U) (k : ℕ) (g : G) : Set G :=
  sys.toDiscreteControlSystem.controllableUpTo k g

theorem controllableUpTo_def (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.controllableUpTo k g = sys.toDiscreteControlSystem.controllableUpTo k g := by
  simp [controllableUpTo]

/-- Positive-time reachable set `ℛ(g)` of a linear control system. -/
def reachable (sys : LinearControlSystem I G U) (g : G) : Set G :=
  sys.toDiscreteControlSystem.reachable g

theorem reachable_def (sys : LinearControlSystem I G U) (g : G) :
    sys.reachable g = sys.toDiscreteControlSystem.reachable g := by simp [reachable]

/-- Positive-time controllable set `𝒞(g)` of a linear control system. -/
def controllable (sys : LinearControlSystem I G U) (g : G) : Set G :=
  sys.toDiscreteControlSystem.controllable g

theorem controllable_def (sys : LinearControlSystem I G U) (g : G) :
    sys.controllable g = sys.toDiscreteControlSystem.controllable g := by simp [controllable]

/-- Forward accessibility of a linear control system. -/
def IsForwardAccessible (sys : LinearControlSystem I G U) : Prop :=
  sys.toDiscreteControlSystem.IsForwardAccessible

theorem isForwardAccessible_def (sys : LinearControlSystem I G U) :
    sys.IsForwardAccessible ↔ sys.toDiscreteControlSystem.IsForwardAccessible := by
  simp [IsForwardAccessible]

/-- Backward accessibility of a linear control system. -/
def IsBackwardAccessible (sys : LinearControlSystem I G U) : Prop :=
  sys.toDiscreteControlSystem.IsBackwardAccessible

theorem isBackwardAccessible_def (sys : LinearControlSystem I G U) :
    sys.IsBackwardAccessible ↔ sys.toDiscreteControlSystem.IsBackwardAccessible := by
  simp [IsBackwardAccessible]

/-- Accessibility of a linear control system. -/
def IsAccessible (sys : LinearControlSystem I G U) : Prop :=
  sys.toDiscreteControlSystem.IsAccessible

theorem isAccessible_def (sys : LinearControlSystem I G U) :
    sys.IsAccessible ↔ sys.toDiscreteControlSystem.IsAccessible := by
  simp [IsAccessible]

/-- Global controllability of a linear control system. -/
def IsControllable (sys : LinearControlSystem I G U) : Prop :=
  sys.toDiscreteControlSystem.IsControllable

theorem isControllable_def (sys : LinearControlSystem I G U) :
    sys.IsControllable ↔ sys.toDiscreteControlSystem.IsControllable := by
  simp [IsControllable]

@[simp]
theorem traj_zero (sys : LinearControlSystem I G U) (g : G) (u : ControlSeq U) :
    sys.traj 0 g u = g :=
  sys.toDiscreteControlSystem.traj_zero g u

@[simp]
theorem traj_succ (sys : LinearControlSystem I G U) (k : ℕ) (g : G) (u : ControlSeq U) :
    sys.traj (k + 1) g u = sys.f (sys.traj k g u) (u k).1 :=
  sys.toDiscreteControlSystem.traj_succ k g u

theorem f_one_zero (sys : LinearControlSystem I G U) : sys.f 1 0 = 1 := by
  rw [sys.f_zero, map_one]

/-- The constant-zero control sequence. -/
def zeroControlSeq (sys : LinearControlSystem I G U) : ControlSeq U :=
  fun _ ↦ ⟨0, sys.zero_mem_U⟩

@[simp]
theorem zeroControlSeq_apply (sys : LinearControlSystem I G U) (j : ℕ) :
    sys.zeroControlSeq j = ⟨0, sys.zero_mem_U⟩ := by simp [zeroControlSeq]

@[simp]
theorem traj_one_zeroControlSeq (sys : LinearControlSystem I G U) (k : ℕ) :
    sys.traj k 1 sys.zeroControlSeq = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [traj_succ, ih, zeroControlSeq_apply, sys.f_one_zero]

theorem one_mem_reachableAt (sys : LinearControlSystem I G U) (k : ℕ) :
    (1 : G) ∈ sys.reachableAt k 1 :=
  ⟨sys.zeroControlSeq, sys.traj_one_zeroControlSeq k⟩

theorem one_mem_controllableAt (sys : LinearControlSystem I G U) (k : ℕ) :
    (1 : G) ∈ sys.controllableAt k 1 :=
  ⟨sys.zeroControlSeq, sys.traj_one_zeroControlSeq k⟩

theorem one_mem_reachable (sys : LinearControlSystem I G U) :
    (1 : G) ∈ sys.reachable 1 :=
  Set.mem_iUnion₂.mpr ⟨1, le_rfl, sys.one_mem_reachableAt 1⟩

theorem one_mem_controllable (sys : LinearControlSystem I G U) :
    (1 : G) ∈ sys.controllable 1 :=
  Set.mem_iUnion₂.mpr ⟨1, le_rfl, sys.one_mem_controllableAt 1⟩

/-- For each `u ∈ U`, the state transition `g ↦ f(g, u)` as a homeomorphism `G ≃ₜ G`. -/
def homeomorphStep (sys : LinearControlSystem I G U) (u : V) (hu : u ∈ U) : G ≃ₜ G where
  toFun g := sys.f g u
  invFun g := sys.f₀.symm ((sys.f 1 u)⁻¹ * g)
  left_inv g := by
    dsimp only
    rw [sys.transl u hu g, inv_mul_cancel_left, ContinuousMulEquiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    rw [sys.transl u hu, ContinuousMulEquiv.apply_symm_apply, mul_inv_cancel_left]
  continuous_toFun := sys.toDiscreteControlSystem.continuous_f u hu
  continuous_invFun := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    exact sys.f₀.symm.continuous.comp (continuous_const.mul continuous_id)

@[simp]
theorem homeomorphStep_apply (sys : LinearControlSystem I G U) (u : V) (hu : u ∈ U) (g : G) :
    sys.homeomorphStep u hu g = sys.f g u := by simp [homeomorphStep]

@[simp]
theorem homeomorphStep_symm_apply (sys : LinearControlSystem I G U) (u : V) (hu : u ∈ U) (g : G) :
    (sys.homeomorphStep u hu).symm g = sys.f₀.symm ((sys.f 1 u)⁻¹ * g) := by
  simp [homeomorphStep]

/-- For fixed `k` and `u`, the trajectory map `g ↦ φ(k, g, u)` is a homeomorphism `G ≃ₜ G`. -/
def homeomorphTraj (sys : LinearControlSystem I G U) : ℕ → ControlSeq U → (G ≃ₜ G)
  | 0, _ => Homeomorph.refl G
  | k + 1, u => (sys.homeomorphTraj k u).trans (sys.homeomorphStep (u k).1 (u k).2)

theorem homeomorphTraj_zero (sys : LinearControlSystem I G U) (u : ControlSeq U) (g : G) :
    sys.homeomorphTraj 0 u g = g := by simp [homeomorphTraj]

theorem homeomorphTraj_succ (sys : LinearControlSystem I G U) (k : ℕ) (u : ControlSeq U) (g : G) :
    sys.homeomorphTraj (k + 1) u g = sys.f (sys.homeomorphTraj k u g) (u k).1 := by
  simp [homeomorphTraj]

@[simp]
theorem homeomorphTraj_apply (sys : LinearControlSystem I G U) (k : ℕ) (u : ControlSeq U) (g : G) :
    sys.homeomorphTraj k u g = sys.traj k g u := by
  induction k with
  | zero => rw [homeomorphTraj_zero, traj_zero]
  | succ k ih => rw [homeomorphTraj_succ, ih, traj_succ]

/-- Compactness of the shift space `𝒰 = ℕ → U` (`Remark`, item 1, `main.tex:339-342`). -/
theorem compactSpace_controlSeq (sys : LinearControlSystem I G U) :
    CompactSpace (ControlSeq U) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp sys.isCompact_U
  exact Pi.compactSpace

/-- Continuity of `u ↦ φ(k, g, u)` on the shift space `ControlSeq U`. -/
theorem continuous_traj_controlSeq (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    Continuous (fun u : ControlSeq U ↦ sys.traj k g u) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    have h1 : Continuous (fun u : ControlSeq U ↦ sys.f 1 (u k).1) :=
      (continuousOn_iff_continuous_domRestrict.mp sys.continuousOn_f_one).comp (continuous_apply k)
    have h2 : Continuous (fun u : ControlSeq U ↦ sys.f₀ (sys.traj k g u)) :=
      sys.f₀.continuous.comp ih
    have heq : (fun u : ControlSeq U ↦ sys.traj (k + 1) g u) =
        fun u : ControlSeq U ↦ sys.f 1 (u k).1 * sys.f₀ (sys.traj k g u) := by
      funext u
      rw [traj_succ, sys.transl (u k).1 (u k).2]
    rw [heq]
    exact h1.mul h2

/-- Every exact-time reachable set `ℛ_k(g)` is compact (hence closed in Hausdorff `G`). -/
theorem isCompact_reachableAt (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    IsCompact (sys.reachableAt k g) := by
  have hcomp : CompactSpace (ControlSeq U) := sys.compactSpace_controlSeq
  exact isCompact_range (sys.continuous_traj_controlSeq k g)

/-- Natural-number iterates `f₀^k : G ≃ₜ* G` (`k ∈ ℕ`) of the drift automorphism. -/
def autNatPow (sys : LinearControlSystem I G U) : ℕ → (G ≃ₜ* G)
  | 0 => ContinuousMulEquiv.refl G
  | k + 1 => (sys.autNatPow k).trans sys.f₀

@[simp]
theorem autNatPow_zero (sys : LinearControlSystem I G U) (g : G) :
    sys.autNatPow 0 g = g := by simp [autNatPow]

@[simp]
theorem autNatPow_succ (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.autNatPow (k + 1) g = sys.f₀ (sys.autNatPow k g) := by simp [autNatPow]

@[simp]
theorem autNatPow_one (sys : LinearControlSystem I G U) :
    sys.autNatPow 1 = sys.f₀ := by
  ext g; simp

theorem autNatPow_add (sys : LinearControlSystem I G U) (a b : ℕ) (g : G) :
    sys.autNatPow (a + b) g = sys.autNatPow a (sys.autNatPow b g) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, autNatPow_succ, ih, autNatPow_succ]

theorem autNatPow_comm (sys : LinearControlSystem I G U) (a b : ℕ) (g : G) :
    sys.autNatPow a (sys.autNatPow b g) = sys.autNatPow b (sys.autNatPow a g) := by
  rw [← sys.autNatPow_add, ← sys.autNatPow_add, Nat.add_comm]

/-- Integer powers `f₀^n : G ≃ₜ* G` (`n ∈ ℤ`) of the drift automorphism. -/
def autPow (sys : LinearControlSystem I G U) : ℤ → (G ≃ₜ* G)
  | (n : ℕ) => sys.autNatPow n
  | Int.negSucc n => (sys.autNatPow (n + 1)).symm

@[simp]
theorem autPow_zero (sys : LinearControlSystem I G U) (g : G) :
    sys.autPow 0 g = g := by simp [autPow]

@[simp]
theorem autPow_one (sys : LinearControlSystem I G U) :
    sys.autPow 1 = sys.f₀ := by
  ext g; simp [autPow]

@[simp]
theorem autPow_natCast (sys : LinearControlSystem I G U) (k : ℕ) :
    sys.autPow k = sys.autNatPow k := by simp [autPow]

@[simp]
theorem autPow_negSucc (sys : LinearControlSystem I G U) (k : ℕ) :
    sys.autPow (Int.negSucc k) = (sys.autNatPow (k + 1)).symm := by simp [autPow]

theorem autPow_neg (sys : LinearControlSystem I G U) (n : ℤ) :
    sys.autPow (-n) = (sys.autPow n).symm := by
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      ext g
      change sys.autNatPow 0 g = (sys.autNatPow 0).symm g
      rw [autNatPow]
      rfl
    | succ n =>
      have hneg : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
      rw [hneg]
      simp [autPow]
  | negSucc n =>
    rw [Int.neg_negSucc, autPow_natCast, autPow_negSucc, ContinuousMulEquiv.symm_symm]

theorem autPow_add (sys : LinearControlSystem I G U) (m n : ℤ) (g : G) :
    sys.autPow (m + n) g = sys.autPow m (sys.autPow n g) := by
  have hcancel : ∀ a b : ℕ,
      sys.autNatPow b ((sys.autNatPow (a + b)).symm g) = (sys.autNatPow a).symm g := by
    intro a b
    apply (sys.autNatPow a).injective
    rw [(sys.autNatPow a).apply_symm_apply, sys.autNatPow_comm a b, ← sys.autNatPow_add b a,
      Nat.add_comm b a, (sys.autNatPow (a + b)).apply_symm_apply]
  have hcancel' : ∀ a b : ℕ,
      (sys.autNatPow (a + b)).symm (sys.autNatPow b g) = (sys.autNatPow a).symm g := by
    intro a b
    apply (sys.autNatPow (a + b)).injective
    rw [(sys.autNatPow (a + b)).apply_symm_apply, Nat.add_comm a b, sys.autNatPow_add b a,
      (sys.autNatPow a).apply_symm_apply]
  have hcomm_symm : ∀ (a b : ℕ) (y : G),
      sys.autNatPow b ((sys.autNatPow a).symm y) =
        (sys.autNatPow a).symm (sys.autNatPow b y) := by
    intro a b y
    apply (sys.autNatPow a).injective
    rw [(sys.autNatPow a).apply_symm_apply, sys.autNatPow_comm a b,
      (sys.autNatPow a).apply_symm_apply]
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.natCast_add, autPow_natCast,
        autPow_natCast, autPow_natCast]
      exact sys.autNatPow_add m n g
    | negSucc n =>
      rw [Int.ofNat_eq_natCast]
      rcases le_total m (n + 1) with hle | hle
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have heq : (m : ℤ) + Int.negSucc n = -(d : ℤ) := by omega
        rw [heq, autPow_neg, autPow_natCast, autPow_negSucc, hd]
        have hc := hcancel d m
        rw [Nat.add_comm] at hc
        exact hc.symm
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have heq : (m : ℤ) + Int.negSucc n = (d : ℤ) := by omega
        rw [heq, autPow_natCast, autPow_natCast, autPow_negSucc, hd, sys.autNatPow_add (n + 1) d,
          sys.autNatPow_comm (n + 1) d, (sys.autNatPow (n + 1)).apply_symm_apply]
  | negSucc m =>
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      rcases le_total n (m + 1) with hle | hle
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have heq : Int.negSucc m + (n : ℤ) = -(d : ℤ) := by omega
        rw [heq, autPow_neg, autPow_natCast, autPow_negSucc, hd]
        have hc := hcancel' d n
        rw [Nat.add_comm] at hc
        exact hc.symm
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have heq : Int.negSucc m + (n : ℤ) = (d : ℤ) := by omega
        rw [heq, autPow_natCast, autPow_natCast, autPow_negSucc, hd]
        apply (sys.autNatPow (m + 1)).injective
        rw [(sys.autNatPow (m + 1)).apply_symm_apply, ← sys.autNatPow_add (m + 1) d]
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq, autPow_negSucc, autPow_negSucc, autPow_negSucc]
      apply (sys.autNatPow (m + n + 2)).injective
      rw [(sys.autNatPow (m + n + 2)).apply_symm_apply]
      have hidx : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hidx, sys.autNatPow_add (m + 1) (n + 1), hcomm_symm (m + 1) (n + 1),
        (sys.autNatPow (n + 1)).apply_symm_apply, (sys.autNatPow (m + 1)).apply_symm_apply]

/-- The reversed linear control system `h_{k+1} = f̃(h_k, u_k) = f_u⁻¹(1) * f₀⁻¹(h_k)`
(`main.tex:457-461`). -/
def reverse (sys : LinearControlSystem I G U) : LinearControlSystem I G U where
  isCompact_U := sys.isCompact_U
  nhds_zero_U := sys.nhds_zero_U
  f₀ := sys.f₀.symm
  f g u := sys.f₀.symm ((sys.f 1 u)⁻¹ * g)
  f_zero g := by
    rw [sys.f_one_zero, inv_one, one_mul]
  transl u _ g := by
    rw [mul_one, map_mul, map_inv]
  continuousOn_f_one := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have heq : (fun u ↦ sys.f₀.symm ((sys.f 1 u)⁻¹ * 1)) =
        fun u ↦ sys.f₀.symm (sys.f 1 u)⁻¹ := by
      funext u; rw [mul_one]
    rw [heq]
    exact sys.f₀.symm.continuous.comp_continuousOn sys.continuousOn_f_one.inv

@[simp]
theorem reverse_f₀ (sys : LinearControlSystem I G U) :
    sys.reverse.f₀ = sys.f₀.symm := by simp [reverse]

@[simp]
theorem reverse_f_apply (sys : LinearControlSystem I G U) (g : G) (u : V) :
    sys.reverse.f g u = sys.f₀.symm ((sys.f 1 u)⁻¹ * g) := by simp [reverse]

theorem reverse_f_f (sys : LinearControlSystem I G U) {u : V} (hu : u ∈ U) (g : G) :
    sys.reverse.f (sys.f g u) u = g := by
  rw [reverse_f_apply]
  exact (sys.homeomorphStep u hu).left_inv g

theorem f_reverse_f (sys : LinearControlSystem I G U) {u : V} (hu : u ∈ U) (g : G) :
    sys.f (sys.reverse.f g u) u = g := by
  rw [reverse_f_apply]
  exact (sys.homeomorphStep u hu).right_inv g

/-- Every exact-time controllable set `𝒞_k(g)` is compact. -/
theorem isCompact_controllableAt (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    IsCompact (sys.controllableAt k g) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have heq : sys.controllableAt k g =
      Set.range (fun u : ControlSeq U ↦ (sys.homeomorphTraj k u).symm g) := by
    ext y
    rw [sys.controllableAt_def]
    simp only [DiscreteControlSystem.mem_controllableAt_iff, Set.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [← sys.traj_def] at hu
      rw [← sys.homeomorphTraj_apply k u y] at hu
      rw [← hu, Homeomorph.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      rw [← sys.traj_def, ← sys.homeomorphTraj_apply k u, Homeomorph.apply_symm_apply]
  rw [heq]
  have hcomp : CompactSpace (ControlSeq U) := sys.compactSpace_controlSeq
  refine isCompact_range ?_
  have hcont_f1 : Continuous (fun w : U ↦ sys.f 1 w.1) :=
    continuousOn_iff_continuous_domRestrict.mp sys.continuousOn_f_one
  have hjoint : ∀ m : ℕ,
      Continuous (fun p : ControlSeq U × G ↦ (sys.homeomorphTraj m p.1).symm p.2) := by
    intro m
    induction m with
    | zero =>
      have h0 : (fun p : ControlSeq U × G ↦ (sys.homeomorphTraj 0 p.1).symm p.2) = Prod.snd := by
        funext p; simp [homeomorphTraj]
      rw [h0]
      exact continuous_snd
    | succ m ihm =>
      have hstep : (fun p : ControlSeq U × G ↦ (sys.homeomorphTraj (m + 1) p.1).symm p.2) =
          fun p ↦ (sys.homeomorphTraj m p.1).symm
            (sys.f₀.symm ((sys.f 1 (p.1 m).1)⁻¹ * p.2)) := by
        funext p
        rw [homeomorphTraj]
        change (sys.homeomorphTraj m p.1).symm
          ((sys.homeomorphStep (p.1 m).1 (p.1 m).2).symm p.2) = _
        rw [homeomorphStep_symm_apply]
      rw [hstep]
      have harg : Continuous (fun p : ControlSeq U × G ↦
          sys.f₀.symm ((sys.f 1 (p.1 m).1)⁻¹ * p.2)) :=
        sys.f₀.symm.continuous.comp
          (((hcont_f1.comp ((continuous_apply m).comp continuous_fst)).inv).mul continuous_snd)
      exact ihm.comp (continuous_fst.prodMk harg)
  exact hjoint k |>.comp (continuous_id.prodMk continuous_const)

end Basic

/-! ### 3. Induced Quotient System on `G ⧸ N` -/

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
  {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}

/-- The continuous automorphism `f̄₀ : (G ⧸ N) ≃ₜ* (G ⧸ N)` induced on the quotient by a normal
subgroup `N` invariant under `f₀` and `f₀⁻¹`. -/
def quotientAut (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N) :
    (G ⧸ N) ≃ₜ* (G ⧸ N) where
  toMulEquiv :=
    { toFun := Quotient.lift (fun g ↦ (QuotientGroup.mk (sys.f₀ g) : G ⧸ N)) fun a b hab ↦ by
        have hab' : a⁻¹ * b ∈ N := (QuotientGroup.leftRel_apply).mp hab
        apply QuotientGroup.eq.mpr
        rw [← map_inv, ← map_mul]
        exact (hN _ hab').1
      invFun := Quotient.lift (fun g ↦ (QuotientGroup.mk (sys.f₀.symm g) : G ⧸ N))
        fun a b hab ↦ by
          have hab' : a⁻¹ * b ∈ N := (QuotientGroup.leftRel_apply).mp hab
          apply QuotientGroup.eq.mpr
          rw [← map_inv, ← map_mul]
          exact (hN _ hab').2
      left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        change (QuotientGroup.mk (sys.f₀.symm (sys.f₀ g)) : G ⧸ N) = QuotientGroup.mk g
        rw [sys.f₀.symm_apply_apply]
      right_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        change (QuotientGroup.mk (sys.f₀ (sys.f₀.symm g)) : G ⧸ N) = QuotientGroup.mk g
        rw [sys.f₀.apply_symm_apply]
      map_mul' := fun q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun g₁ ↦
        QuotientGroup.induction_on q₂ fun g₂ ↦ by
          change (QuotientGroup.mk (sys.f₀ (g₁ * g₂)) : G ⧸ N) =
            QuotientGroup.mk (sys.f₀ g₁) * QuotientGroup.mk (sys.f₀ g₂)
          rw [map_mul, QuotientGroup.mk_mul] }
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp sys.f₀.continuous)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp sys.f₀.symm.continuous)

@[simp]
theorem quotientAut_mk (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N) (g : G) :
    sys.quotientAut N hN (QuotientGroup.mk g) = QuotientGroup.mk (sys.f₀ g) := by
  simp only [quotientAut]
  rfl

@[simp]
theorem quotientAut_symm_mk (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N) (g : G) :
    (sys.quotientAut N hN).symm (QuotientGroup.mk g) = QuotientGroup.mk (sys.f₀.symm g) := by
  rw [ContinuousMulEquiv.symm_apply_eq, quotientAut_mk, sys.f₀.apply_symm_apply]

/-- The induced discrete-time linear control system
`x_{k+1} = f̄(x_k, u_k) = π(f(1, u_k)) * f̄₀(x_k)` on `G ⧸ N`
(`main.tex:1007-1013`). -/
def quotient (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N) :
    DiscreteControlSystem (G ⧸ N) U where
  nonempty_U := sys.nonempty_U
  f q u := (QuotientGroup.mk (sys.f 1 u) : G ⧸ N) * sys.quotientAut N hN q
  continuous_f u _ := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    exact continuous_const.mul (sys.quotientAut N hN).continuous

@[simp]
theorem quotient_f_mk (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N) (g : G) {u : V} (hu : u ∈ U) :
    (sys.quotient N hN).f (QuotientGroup.mk g) u = QuotientGroup.mk (sys.f g u) := by
  simp only [quotient, quotientAut_mk]
  rw [← QuotientGroup.mk_mul, sys.transl u hu g]

/-- The quotient projection intertwines trajectories: `π(φ(k, g, u)) = φ̄(k, π(g), u)`. -/
theorem quotient_traj_mk (sys : LinearControlSystem I G U) (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N)
    (k : ℕ) (g : G) (u : ControlSeq U) :
    (sys.quotient N hN).traj k (QuotientGroup.mk g) u =
      QuotientGroup.mk (sys.traj k g u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [DiscreteControlSystem.traj_succ, ih, sys.quotient_f_mk N hN _ (u k).2, traj_succ]

end Quotient

end LinearControlSystem

end Papers.arxiv_2302_00145
