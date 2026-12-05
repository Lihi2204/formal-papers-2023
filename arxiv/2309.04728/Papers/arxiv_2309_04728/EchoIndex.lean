module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.SkewProduct
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Local Attractors, Pullback Kernels, Echo State Property, and Echo Index

This module formalizes Section 1.2 of Peter Ashwin and Andrea Ceni, *"Transitions in echo index and
dependence on input repetitions"* (`arXiv:2309.04728`), developing entire solutions, pullback image
sets $X_{-n,0}(\mathbf{v})$, pullback kernels $X_0(\mathbf{v})$, asymmetric Hausdorff
semidistances, global pullback attraction, the Echo State Property (ESP), uniformly attracting
entire solutions (UAESs), the echo index $\mathcal{I}(\mathbf{v})$, and consistent echo sets under
standard Lean axioms.

## Main declarations

* `IsEntireSolution`, `IsEntireSolution.shift`, `IsEntireSolution.apply_add_nat`: bi-infinite
  solutions $x[k+1] = f(x[k], v[k])$, shift equivariance, and forward cocycle evolution.
* `pullbackImage`, `pullbackImageOn`, `pullbackImage_succ`, `pullbackImage_anti`,
  `pullbackKernel`, `mem_pullbackKernel_iff_exists_entireSolution`, `nonempty_pullbackKernel`:
  nested pullback image sets $X_{-n,0}(\mathbf{v}) = \Phi_{n,\sigma^{-n}(\mathbf{v})}(X)$ and the
  Tychonoff characterization of $X_0(\mathbf{v}) = \bigcap_{n > 0} X_{-n,0}(\mathbf{v})$ as the set
  of zero-time states of entire solutions.
* `asymHausdorffDist`, `pointPullbackDist`, `IsGloballyPullbackAttracting`,
  `HasEchoStateProperty`, `hasEchoStateProperty_iff_forall_pullbackKernel_singleton`:
  asymmetric Hausdorff semidistance $h(A, B) = \sup_{y \in A} \inf_{z \in B} d(y, z)$, global
  pullback attraction, and singleton pullback-kernel characterizations of the Echo State Property.
* `IsPullbackAttractedTo`, `IsUAES`, `IsEchoIndexFamily`, `echoIndex`, `echoIndex_shift`,
  `le_echoIndex_of_card_uaes`, `echoIndex_eq_top_of_infinite_uaes`, `HasConsistentEcho`:
  uniformly attracting entire solutions, shift invariance of the echo index
  $\mathcal{I}(\mathbf{v})$, lower bounds from finite/infinite families of distinct UAESs, and
  consistent echo sets.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 1.2: `IsEntireSolution`, `pullbackImage`,
    `pullbackKernel`, `mem_pullbackKernel_iff_exists_entireSolution`, `nonempty_pullbackKernel`.
  - Section 1.2 (Manjunath–Jaeger ESP criterion): `asymHausdorffDist`, `pointPullbackDist`,
    `IsGloballyPullbackAttracting`, `HasEchoStateProperty`,
    `hasEchoStateProperty_iff_forall_pullbackKernel_singleton`.
  - Section 1.2 (Ceni et al. echo index $\mathcal{I}(\mathbf{v})$ and consistent echo):
    `IsPullbackAttractedTo`, `IsUAES`, `IsEchoIndexFamily`, `echoIndex`, `echoIndex_shift`,
    `le_echoIndex_of_card_uaes`, `echoIndex_eq_top_of_infinite_uaes`, `HasConsistentEcho`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Entire solutions -/

section EntireSolutions

/-- A bi-infinite trajectory `x : ℤ → X` is an *entire solution* of the input-driven system
$x[k+1] = f(x[k], v[k])$ for input sequence `v : ℤ → U` if $x(k+1) = f(x(k), v(k))$ holds for all
$k \in \mathbb{Z}$. -/
def IsEntireSolution {X U : Type*} (f : X → U → X) (v : ℤ → U) (x : ℤ → X) : Prop :=
  ∀ k : ℤ, x (k + 1) = f (x k) (v k)

/-- Definitional expansion of `IsEntireSolution`. -/
theorem isEntireSolution_def {X U : Type*} (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsEntireSolution f v x ↔ ∀ k : ℤ, x (k + 1) = f (x k) (v k) := Iff.rfl

@[simp, grind =]
theorem isEntireSolution_iff {X U : Type*} (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsEntireSolution f v x ↔ ∀ k : ℤ, x (k + 1) = f (x k) (v k) := Iff.rfl

/-- Shift equivariance: if `x` is an entire solution for `v`, then `shift m x` is an entire
solution for `shift m v` for every $m \in \mathbb{Z}$. -/
theorem IsEntireSolution.shift {X U : Type*} {f : X → U → X} {v : ℤ → U} {x : ℤ → X}
    (hx : IsEntireSolution f v x) (m : ℤ) :
    IsEntireSolution f (SymbolicDynamics.FullShift.shift m v)
      (SymbolicDynamics.FullShift.shift m x) := by
  intro k
  simp only [shift_apply]
  have hidx : m + (k + 1) = (m + k) + 1 := by omega
  rw [hidx]
  exact hx (m + k)

/-- Forward cocycle evolution along an entire solution:
$x(k + n) = \Phi_{n, \sigma^k(\mathbf{v})}(x(k))$ for all $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem IsEntireSolution.apply_add_nat {X U : Type*} {f : X → U → X} {v : ℤ → U} {x : ℤ → X}
    (hx : IsEntireSolution f v x) (k : ℤ) (n : ℕ) :
    x (k + (n : ℤ)) = cocycle f n (SymbolicDynamics.FullShift.shift k v) (x k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ, ← ih, shift_apply]
    have hidx : k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℤ)) + 1 := by push_cast; ring
    rw [hidx]
    exact hx (k + (n : ℤ))

/-- Backward-window cocycle identity along an entire solution:
$x(k) = \Phi_{n, \sigma^{k-n}(\mathbf{v})}(x(k - n))$ for all $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem IsEntireSolution.apply_sub_nat {X U : Type*} {f : X → U → X} {v : ℤ → U} {x : ℤ → X}
    (hx : IsEntireSolution f v x) (k : ℤ) (n : ℕ) :
    x k = cocycle f n (SymbolicDynamics.FullShift.shift (k - (n : ℤ)) v) (x (k - (n : ℤ))) := by
  have h := hx.apply_add_nat (k - (n : ℤ)) n
  have hidx : k - (n : ℤ) + (n : ℤ) = k := sub_add_cancel k (n : ℤ)
  rw [hidx] at h
  exact h

/-- Zero-time cocycle identity along an entire solution:
$x(0) = \Phi_{n, \sigma^{-n}(\mathbf{v})}(x(-n))$ for all $n \in \mathbb{N}$. -/
theorem IsEntireSolution.apply_neg_nat {X U : Type*} {f : X → U → X} {v : ℤ → U} {x : ℤ → X}
    (hx : IsEntireSolution f v x) (n : ℕ) :
    x 0 = cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) (x (-(n : ℤ))) := by
  simpa using hx.apply_sub_nat 0 n

/-- Two entire solutions for the same input that agree at time $k_0$ agree at all times
$k \ge k_0$. -/
theorem IsEntireSolution.eq_of_eq_at {X U : Type*} {f : X → U → X} {v : ℤ → U}
    {x₁ x₂ : ℤ → X} (hx₁ : IsEntireSolution f v x₁) (hx₂ : IsEntireSolution f v x₂)
    {k₀ k : ℤ} (heq : x₁ k₀ = x₂ k₀) (hk : k₀ ≤ k) :
    x₁ k = x₂ k := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = k₀ + (n : ℤ) := ⟨(k - k₀).toNat, by omega⟩
  rw [hx₁.apply_add_nat k₀ n, hx₂.apply_add_nat k₀ n, heq]

end EntireSolutions

/-! ### Pullback image sets and pullback kernel -/

section PullbackKernel

/-- Pullback image $X_{-n, 0}(\mathbf{v}) := \Phi_{n, \sigma^{-n}(\mathbf{v})}(X)$ over a past
time window of length $n \in \mathbb{N}$. -/
def pullbackImage {X U : Type*} (f : X → U → X) (v : ℤ → U) (n : ℕ) : Set X :=
  Set.range (cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v))

/-- Definitional expansion of `pullbackImage`. -/
theorem pullbackImage_def {X U : Type*} (f : X → U → X) (v : ℤ → U) (n : ℕ) :
    pullbackImage f v n =
      Set.range (cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v)) := rfl

@[simp, grind =]
theorem mem_pullbackImage_iff {X U : Type*} {f : X → U → X} {v : ℤ → U} {n : ℕ} {x₀ : X} :
    x₀ ∈ pullbackImage f v n ↔
      ∃ y : X, cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) y = x₀ := Iff.rfl

/-- Pullback image of a subset $K \subseteq X$, $\Phi_{n, \sigma^{-n}(\mathbf{v})}(K)$. -/
def pullbackImageOn {X U : Type*} (f : X → U → X) (K : Set X) (v : ℤ → U) (n : ℕ) : Set X :=
  cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) '' K

/-- Definitional expansion of `pullbackImageOn`. -/
theorem pullbackImageOn_def {X U : Type*} (f : X → U → X) (K : Set X) (v : ℤ → U) (n : ℕ) :
    pullbackImageOn f K v n =
      cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) '' K := rfl

@[simp, grind =]
theorem mem_pullbackImageOn_iff {X U : Type*} {f : X → U → X} {K : Set X} {v : ℤ → U}
    {n : ℕ} {x₀ : X} :
    x₀ ∈ pullbackImageOn f K v n ↔
      ∃ y ∈ K, cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) y = x₀ := Iff.rfl

@[simp]
theorem pullbackImageOn_univ {X U : Type*} (f : X → U → X) (v : ℤ → U) (n : ℕ) :
    pullbackImageOn f Set.univ v n = pullbackImage f v n := by
  ext x₀
  simp

@[simp]
theorem pullbackImage_zero {X U : Type*} (f : X → U → X) (v : ℤ → U) :
    pullbackImage f v 0 = Set.univ := by
  ext x₀
  simp

/-- One-step recursion
$X_{-n-1, 0}(\mathbf{v}) = \Phi_{n, \sigma^{-n}(\mathbf{v})}(f_{v[-n-1]}(X))$. -/
theorem pullbackImage_succ {X U : Type*} (f : X → U → X) (v : ℤ → U) (n : ℕ) :
    pullbackImage f v (n + 1) =
      cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v) ''
        Set.range (fiberMap f (v (-((n + 1 : ℕ) : ℤ)))) := by
  ext x₀
  simp only [mem_pullbackImage_iff, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  have hstep : ∀ y : X,
      cocycle f (n + 1) (SymbolicDynamics.FullShift.shift (-((n + 1 : ℕ) : ℤ)) v) y =
        cocycle f n (SymbolicDynamics.FullShift.shift (-(n : ℤ)) v)
          (fiberMap f (v (-((n + 1 : ℕ) : ℤ))) y) := by
    intro y
    rw [cocycle_add f n 1 (SymbolicDynamics.FullShift.shift (-((n + 1 : ℕ) : ℤ)) v) y]
    have hsh : SymbolicDynamics.FullShift.shift ((1 : ℕ) : ℤ)
        (SymbolicDynamics.FullShift.shift (-((n + 1 : ℕ) : ℤ)) v) =
        SymbolicDynamics.FullShift.shift (-(n : ℤ)) v := by
      rw [← shift_add]
      congr 1
      omega
    have h1 : cocycle f 1 (SymbolicDynamics.FullShift.shift (-((n + 1 : ℕ) : ℤ)) v) y =
        fiberMap f (v (-((n + 1 : ℕ) : ℤ))) y := by
      simp [shift_apply, fiberMap_apply]
    rw [hsh, h1]
  simp only [hstep]

/-- One-step nesting $X_{-n-1, 0}(\mathbf{v}) \subseteq X_{-n, 0}(\mathbf{v})$. -/
theorem pullbackImage_succ_subset {X U : Type*} (f : X → U → X) (v : ℤ → U) (n : ℕ) :
    pullbackImage f v (n + 1) ⊆ pullbackImage f v n := by
  rw [pullbackImage_succ, pullbackImage_def]
  exact Set.image_subset_range _ _

/-- Antitone nesting $X_{-n, 0}(\mathbf{v}) \subseteq X_{-m, 0}(\mathbf{v})$ for $m \le n$. -/
theorem pullbackImage_anti {X U : Type*} (f : X → U → X) (v : ℤ → U) :
    Antitone (pullbackImage f v) :=
  antitone_nat_of_succ_le (pullbackImage_succ_subset f v)

/-- Each pullback image $X_{-n, 0}(\mathbf{v})$ is compact when $X$ is compact and $f$ is
jointly continuous. -/
theorem isCompact_pullbackImage {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [CompactSpace X] {f : X → U → X} (hf : Continuous (Function.uncurry f))
    (v : ℤ → U) (n : ℕ) :
    IsCompact (pullbackImage f v n) :=
  isCompact_range (continuous_cocycle_apply hf n _)

/-- Each pullback image $X_{-n, 0}(\mathbf{v})$ is nonempty when $X$ is nonempty. -/
theorem nonempty_pullbackImage {X U : Type*} [Nonempty X] (f : X → U → X) (v : ℤ → U) (n : ℕ) :
    (pullbackImage f v n).Nonempty :=
  Set.range_nonempty _

/-- Pullback kernel $X_0(\mathbf{v}) := \bigcap_{n \in \mathbb{N}} X_{-n, 0}(\mathbf{v})$ of
states reachable over arbitrarily long past input windows. -/
def pullbackKernel {X U : Type*} (f : X → U → X) (v : ℤ → U) : Set X :=
  ⋂ n : ℕ, pullbackImage f v n

/-- Definitional expansion of `pullbackKernel`. -/
theorem pullbackKernel_def {X U : Type*} (f : X → U → X) (v : ℤ → U) :
    pullbackKernel f v = ⋂ n : ℕ, pullbackImage f v n := rfl

@[simp, grind =]
theorem mem_pullbackKernel_iff {X U : Type*} {f : X → U → X} {v : ℤ → U} {x₀ : X} :
    x₀ ∈ pullbackKernel f v ↔ ∀ n : ℕ, x₀ ∈ pullbackImage f v n :=
  Set.mem_iInter

/-- Equivalence $X_0(\mathbf{v}) = \bigcap_{n > 0} X_{-n, 0}(\mathbf{v})$. -/
theorem pullbackKernel_eq_iInter_pos {X U : Type*} (f : X → U → X) (v : ℤ → U) :
    pullbackKernel f v = ⋂ n > 0, pullbackImage f v n := by
  ext x₀
  simp only [mem_pullbackKernel_iff, Set.mem_iInter]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m => exact h (m + 1) (Nat.succ_pos m)

/-- The pullback kernel $X_0(\mathbf{v})$ is compact when $X$ is compact Hausdorff and $f$ is
jointly continuous. -/
theorem isCompact_pullbackKernel {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [CompactSpace X] [T2Space X] {f : X → U → X} (hf : Continuous (Function.uncurry f))
    (v : ℤ → U) :
    IsCompact (pullbackKernel f v) :=
  (isClosed_iInter fun n ↦ (isCompact_pullbackImage hf v n).isClosed).isCompact

private def coherentPrefixSet {X U : Type*} (f : X → U → X) (v : ℤ → U) (x₀ : X)
    (N : ℕ) : Set (ℕ → X) :=
  {y : ℕ → X | y 0 = x₀ ∧ ∀ n < N, f (y (n + 1)) (v (-((n + 1 : ℕ) : ℤ))) = y n}

private lemma isClosed_coherentPrefixSet {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [T2Space X] {f : X → U → X} (hf : Continuous (Function.uncurry f))
    (v : ℤ → U) (x₀ : X) (N : ℕ) :
    IsClosed (coherentPrefixSet f v x₀ N) := by
  have h0 : IsClosed {y : ℕ → X | y 0 = x₀} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hstep : ∀ n : ℕ, IsClosed {y : ℕ → X | f (y (n + 1)) (v (-((n + 1 : ℕ) : ℤ))) = y n} := by
    intro n
    have hpair : Continuous (fun y : ℕ → X ↦ (y (n + 1), v (-((n + 1 : ℕ) : ℤ)))) :=
      (continuous_apply (n + 1)).prodMk continuous_const
    exact isClosed_eq (hf.comp hpair) (continuous_apply n)
  have heq : coherentPrefixSet f v x₀ N =
      {y : ℕ → X | y 0 = x₀} ∩
        ⋂ (n : ℕ) (_ : n < N), {y : ℕ → X | f (y (n + 1)) (v (-((n + 1 : ℕ) : ℤ))) = y n} := by
    ext y
    simp [coherentPrefixSet]
  rw [heq]
  exact h0.inter (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ hstep n)

private lemma nonempty_coherentPrefixSet {X U : Type*} (f : X → U → X) (v : ℤ → U)
    (x₀ : X) (N : ℕ) (hx₀ : x₀ ∈ pullbackImage f v N) :
    (coherentPrefixSet f v x₀ N).Nonempty := by
  obtain ⟨z, hz⟩ := hx₀
  refine ⟨fun n ↦ cocycle f (N - n) (SymbolicDynamics.FullShift.shift (-(N : ℤ)) v) z, ?_, ?_⟩
  · simpa using hz
  · intro n hn
    dsimp only
    have hsub : N - n = (N - (n + 1)) + 1 := by omega
    rw [hsub, cocycle_succ, shift_apply]
    congr 2
    omega

private lemma coherentPrefixSet_anti {X U : Type*} (f : X → U → X) (v : ℤ → U) (x₀ : X) :
    Antitone (coherentPrefixSet f v x₀) := by
  intro M N hMN y hy
  exact ⟨hy.1, fun n hn ↦ hy.2 n (lt_of_lt_of_le hn hMN)⟩

private def extendBackwardForward {X U : Type*} (f : X → U → X) (v : ℤ → U)
    (y : ℕ → X) (k : ℤ) : X :=
  match k with
  | Int.ofNat m => cocycle f m v (y 0)
  | Int.negSucc m => y (m + 1)

/-- Characterization of the pullback kernel: on a compact Hausdorff state space with jointly
continuous dynamics, $x_0 \in X_0(\mathbf{v})$ if and only if there exists an entire solution
$\mathbf{x}$ for $\mathbf{v}$ with $x[0] = x_0$. -/
theorem mem_pullbackKernel_iff_exists_entireSolution {X U : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [CompactSpace X] [T2Space X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f))
    {v : ℤ → U} {x₀ : X} :
    x₀ ∈ pullbackKernel f v ↔ ∃ x : ℤ → X, IsEntireSolution f v x ∧ x 0 = x₀ := by
  constructor
  · intro hx₀
    have hdir : Directed (· ⊇ ·) (coherentPrefixSet f v x₀) := by
      intro a b
      refine ⟨max a b, coherentPrefixSet_anti f v x₀ (le_max_left a b),
        coherentPrefixSet_anti f v x₀ (le_max_right a b)⟩
    have hne_inter : (⋂ N : ℕ, coherentPrefixSet f v x₀ N).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (coherentPrefixSet f v x₀) hdir
        (fun N ↦ nonempty_coherentPrefixSet f v x₀ N (mem_pullbackKernel_iff.mp hx₀ N))
        (fun N ↦ (isClosed_coherentPrefixSet hf v x₀ N).isCompact)
        (fun N ↦ isClosed_coherentPrefixSet hf v x₀ N)
    obtain ⟨y, hy⟩ := hne_inter
    rw [Set.mem_iInter] at hy
    have hy0 : y 0 = x₀ := (hy 0).1
    have hystep : ∀ n : ℕ, f (y (n + 1)) (v (-((n + 1 : ℕ) : ℤ))) = y n :=
      fun n ↦ (hy (n + 1)).2 n (Nat.lt_succ_self n)
    refine ⟨extendBackwardForward f v y, ?_, ?_⟩
    · intro k
      cases k with
      | ofNat m =>
        have hsucc : (Int.ofNat m) + 1 = Int.ofNat (m + 1) := rfl
        rw [hsucc]
        simp only [extendBackwardForward, cocycle_succ, Int.ofNat_eq_natCast]
      | negSucc m =>
        cases m with
        | zero =>
          have hsucc : (Int.negSucc 0) + 1 = Int.ofNat 0 := rfl
          rw [hsucc]
          simp only [extendBackwardForward, cocycle_zero]
          exact (hystep 0).symm
        | succ m =>
          have hsucc : (Int.negSucc (m + 1)) + 1 = Int.negSucc m := rfl
          rw [hsucc]
          simp only [extendBackwardForward]
          have hneg : Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) := rfl
          rw [hneg]
          exact (hystep (m + 1)).symm
    · simp [extendBackwardForward, hy0]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_pullbackKernel_iff]
    intro n
    exact ⟨x (-(n : ℤ)), (hx.apply_neg_nat n).symm⟩

/-- On a nonempty compact Hausdorff state space with jointly continuous dynamics, the pullback
kernel $X_0(\mathbf{v})$ is always nonempty. -/
theorem nonempty_pullbackKernel {X U : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [Nonempty X] [CompactSpace X] [T2Space X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) :
    (pullbackKernel f v).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (pullbackImage f v) (pullbackImage_succ_subset f v)
    (fun n ↦ nonempty_pullbackImage f v n)
    (isCompact_pullbackImage hf v 0)
    (fun n ↦ (isCompact_pullbackImage hf v n).isClosed)

end PullbackKernel

/-! ### Asymmetric Hausdorff semidistance, global pullback attraction, and ESP -/

section EchoStateProperty

/-- Asymmetric Hausdorff semidistance
$h(A, B) := \sup_{y \in A} \inf_{z \in B} d(y, z)$. -/
def asymHausdorffDist {X : Type*} [PseudoMetricSpace X] (A B : Set X) : ℝ :=
  sSup ((fun y ↦ sInf ((fun z ↦ dist y z) '' B)) '' A)

/-- Definitional expansion of `asymHausdorffDist`. -/
theorem asymHausdorffDist_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    asymHausdorffDist A B = sSup ((fun y ↦ sInf ((fun z ↦ dist y z) '' B)) '' A) := rfl

/-- Asymmetric Hausdorff semidistance from a set $A$ to a singleton $\{x_0\}$,
$h(A, \{x_0\}) = \sup_{y \in A} d(y, x_0)$. -/
def pointPullbackDist {X : Type*} [PseudoMetricSpace X] (A : Set X) (x₀ : X) : ℝ :=
  sSup ((fun y ↦ dist y x₀) '' A)

/-- Definitional expansion of `pointPullbackDist`. -/
theorem pointPullbackDist_def {X : Type*} [PseudoMetricSpace X] (A : Set X) (x₀ : X) :
    pointPullbackDist A x₀ = sSup ((fun y ↦ dist y x₀) '' A) := rfl

@[simp]
theorem asymHausdorffDist_singleton {X : Type*} [PseudoMetricSpace X] (A : Set X) (x₀ : X) :
    asymHausdorffDist A {x₀} = pointPullbackDist A x₀ := by
  simp [asymHausdorffDist_def, pointPullbackDist_def, Set.image_singleton]

/-- Nonnegativity of `pointPullbackDist A x₀`. -/
theorem pointPullbackDist_nonneg {X : Type*} [PseudoMetricSpace X] (A : Set X) (x₀ : X) :
    0 ≤ pointPullbackDist A x₀ :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact dist_nonneg)

/-- Every point $y \in A$ in a bounded set satisfies $d(y, x_0) \le h(A, \{x_0\})$. -/
theorem dist_le_pointPullbackDist {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) {y : X} (hy : y ∈ A) (x₀ : X) :
    dist y x₀ ≤ pointPullbackDist A x₀ := by
  obtain ⟨C, hC⟩ := hA.subset_closedBall x₀
  have hbdd : BddAbove ((fun z ↦ dist z x₀) '' A) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Metric.mem_closedBall.mp (hC hz)
  exact le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- Upper bound `pointPullbackDist A x₀ ≤ C` when $A$ is nonempty and $d(y, x_0) \le C$ for all
$y \in A$. -/
theorem pointPullbackDist_le {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) {x₀ : X} {C : ℝ} (hC : ∀ y ∈ A, dist y x₀ ≤ C) :
    pointPullbackDist A x₀ ≤ C := by
  obtain ⟨y, hy⟩ := hA
  refine csSup_le ⟨dist y x₀, Set.mem_image_of_mem _ hy⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hC z hz

/-- Monotonicity of $n \mapsto h(X_{-n, 0}(\mathbf{v}), \{x_0\})$ on a nonempty compact space. -/
theorem pointPullbackDist_pullbackImage_anti {X U : Type*}
    [TopologicalSpace U] [PseudoMetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) (x₀ : X) :
    Antitone (fun n : ℕ ↦ pointPullbackDist (pullbackImage f v n) x₀) := by
  intro m n hmn
  refine pointPullbackDist_le (nonempty_pullbackImage f v n) ?_
  intro y hy
  exact dist_le_pointPullbackDist (isCompact_pullbackImage hf v m).isBounded
    (pullbackImage_anti f v hmn hy) x₀

/-- An entire solution `x` is *globally (pullback) attracting* for input `v` if
$\lim_{n \to \infty} h(X_{-n, 0}(\mathbf{v}), \{x[0]\}) = 0$. -/
def IsGloballyPullbackAttracting {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) : Prop :=
  IsEntireSolution f v x ∧
    Filter.Tendsto (fun n : ℕ ↦ pointPullbackDist (pullbackImage f v n) (x 0))
      Filter.atTop (nhds 0)

/-- Definitional expansion of `IsGloballyPullbackAttracting`. -/
theorem isGloballyPullbackAttracting_def {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsGloballyPullbackAttracting f v x ↔
      IsEntireSolution f v x ∧
        Filter.Tendsto (fun n : ℕ ↦ pointPullbackDist (pullbackImage f v n) (x 0))
          Filter.atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem isGloballyPullbackAttracting_iff {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsGloballyPullbackAttracting f v x ↔
      IsEntireSolution f v x ∧
        Filter.Tendsto (fun n : ℕ ↦ pointPullbackDist (pullbackImage f v n) (x 0))
          Filter.atTop (nhds 0) := Iff.rfl

/-- If $X_0(\mathbf{v}) = \{x_0\}$ on a nonempty compact metric space, then any entire solution
`x` satisfies $x(0) = x_0$ and is globally pullback attracting. -/
theorem isGloballyPullbackAttracting_of_pullbackKernel_eq_singleton {X U : Type*}
    [TopologicalSpace U] [MetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f))
    {v : ℤ → U} {x₀ : X} (hker : pullbackKernel f v = {x₀})
    {x : ℤ → X} (hx : IsEntireSolution f v x) :
    IsGloballyPullbackAttracting f v x := by
  have hx0_mem : x 0 ∈ pullbackKernel f v :=
    (mem_pullbackKernel_iff_exists_entireSolution hf).mpr ⟨x, hx, rfl⟩
  rw [hker, Set.mem_singleton_iff] at hx0_mem
  refine ⟨hx, ?_⟩
  rw [hx0_mem, Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  have hge : ∀ n : ℕ, ε ≤ pointPullbackDist (pullbackImage f v n) x₀ := by
    intro n
    obtain ⟨m, hnm, hm⟩ := hnot n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pointPullbackDist_nonneg _ x₀)] at hm
    exact le_trans hm (pointPullbackDist_pullbackImage_anti hf v x₀ hnm)
  have hex : ∀ n : ℕ, ∃ y ∈ pullbackImage f v n, ε / 2 ≤ dist y x₀ := by
    intro n
    by_contra! hall
    have hle : pointPullbackDist (pullbackImage f v n) x₀ ≤ ε / 2 :=
      pointPullbackDist_le (nonempty_pullbackImage f v n) fun y hy ↦ le_of_lt (hall y hy)
    linarith [hge n]
  choose y hy_mem hy_dist using hex
  obtain ⟨ystar, _, φ, hφ_mono, hφ_lim⟩ :=
    IsCompact.tendsto_subseq isCompact_univ (fun n ↦ Set.mem_univ (y n))
  have hystar_ker : ystar ∈ pullbackKernel f v := by
    rw [mem_pullbackKernel_iff]
    intro N
    refine (isCompact_pullbackImage hf v N).isClosed.mem_of_tendsto hφ_lim ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    exact pullbackImage_anti f v (le_trans hk (hφ_mono.id_le k)) (hy_mem (φ k))
  rw [hker, Set.mem_singleton_iff] at hystar_ker
  subst hystar_ker
  have hdist_lim : Filter.Tendsto (fun k ↦ dist (y (φ k)) ystar) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hle0 : ε / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_lim
      (Filter.Eventually.of_forall fun k ↦ hy_dist (φ k))
  linarith

/-- Input-driven system (\ref{eq:driven_dynamics}) has the *Echo State Property (ESP)* for input
sequence `v` if there exists a unique entire solution `x` that is globally pullback attracting at
every shift time $k \in \mathbb{Z}$. -/
def HasEchoStateProperty {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) : Prop :=
  ∃! x : ℤ → X, IsEntireSolution f v x ∧
    ∀ k : ℤ, IsGloballyPullbackAttracting f
      (SymbolicDynamics.FullShift.shift k v) (SymbolicDynamics.FullShift.shift k x)

/-- Definitional expansion of `HasEchoStateProperty`. -/
theorem hasEchoStateProperty_def {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) :
    HasEchoStateProperty f v ↔
      ∃! x : ℤ → X, IsEntireSolution f v x ∧
        ∀ k : ℤ, IsGloballyPullbackAttracting f
          (SymbolicDynamics.FullShift.shift k v) (SymbolicDynamics.FullShift.shift k x) := Iff.rfl

@[simp, grind =]
theorem hasEchoStateProperty_iff {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) :
    HasEchoStateProperty f v ↔
      ∃! x : ℤ → X, IsEntireSolution f v x ∧
        ∀ k : ℤ, IsGloballyPullbackAttracting f
          (SymbolicDynamics.FullShift.shift k v) (SymbolicDynamics.FullShift.shift k x) := Iff.rfl

/-- On a nonempty compact metric state space with jointly continuous dynamics, uniqueness of an
entire solution is equivalent to the Echo State Property. -/
theorem hasEchoStateProperty_iff_existsUnique_entireSolution {X U : Type*}
    [TopologicalSpace U] [MetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) :
    HasEchoStateProperty f v ↔ ∃! x : ℤ → X, IsEntireSolution f v x := by
  constructor
  · rintro ⟨x, ⟨hx, hatt⟩, _⟩
    refine ⟨x, hx, fun x' hx' ↦ ?_⟩
    ext k
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ pointPullbackDist (pullbackImage f (SymbolicDynamics.FullShift.shift k v) n)
          (SymbolicDynamics.FullShift.shift k x 0)) Filter.atTop (nhds 0) :=
      (hatt k).2
    have hle : dist (x' k) (x k) ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have hmem : x' k ∈ pullbackImage f (SymbolicDynamics.FullShift.shift k v) n := by
        have hk_mem : SymbolicDynamics.FullShift.shift k x' 0 ∈
            pullbackKernel f (SymbolicDynamics.FullShift.shift k v) :=
          (mem_pullbackKernel_iff_exists_entireSolution hf).mpr
            ⟨SymbolicDynamics.FullShift.shift k x', hx'.shift k, rfl⟩
        simpa [shift_apply] using mem_pullbackKernel_iff.mp hk_mem n
      simpa [shift_apply] using
        dist_le_pointPullbackDist
          (isCompact_pullbackImage hf (SymbolicDynamics.FullShift.shift k v) n).isBounded
          hmem (x k)
    exact dist_le_zero.mp hle
  · rintro ⟨x, hx, huniq⟩
    have hker : ∀ k : ℤ, pullbackKernel f (SymbolicDynamics.FullShift.shift k v) = {x k} := by
      intro k
      ext y₀
      rw [mem_pullbackKernel_iff_exists_entireSolution hf, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : IsEntireSolution f v (SymbolicDynamics.FullShift.shift (-k) z) := by
          simpa [← shift_add] using hz.shift (-k)
        have hzeq := huniq _ hz'
        have hk := congrFun hzeq k
        simpa [shift_apply] using hk
      · rintro rfl
        exact ⟨SymbolicDynamics.FullShift.shift k x, hx.shift k, by simp [shift_apply]⟩
    refine ⟨x, ⟨hx, fun k ↦ isGloballyPullbackAttracting_of_pullbackKernel_eq_singleton hf
      (hker k) (hx.shift k)⟩, fun x' ⟨hx', _⟩ ↦ huniq x' hx'⟩

/-- Manjunath–Jaeger characterization of the Echo State Property: on a nonempty compact metric
state space with jointly continuous dynamics, `HasEchoStateProperty f v` holds if and only if
every time-shifted pullback kernel $X_0(\sigma^k(\mathbf{v}))$ is a singleton. -/
theorem hasEchoStateProperty_iff_forall_pullbackKernel_singleton {X U : Type*}
    [TopologicalSpace U] [MetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) :
    HasEchoStateProperty f v ↔
      ∀ k : ℤ, ∃ x₀ : X, pullbackKernel f (SymbolicDynamics.FullShift.shift k v) = {x₀} := by
  rw [hasEchoStateProperty_iff_existsUnique_entireSolution hf v]
  constructor
  · rintro ⟨x, hx, huniq⟩ k
    refine ⟨x k, ?_⟩
    ext y₀
    rw [mem_pullbackKernel_iff_exists_entireSolution hf, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : IsEntireSolution f v (SymbolicDynamics.FullShift.shift (-k) z) := by
        simpa [← shift_add] using hz.shift (-k)
      have hzeq := huniq _ hz'
      have hk := congrFun hzeq k
      simpa [shift_apply] using hk
    · rintro rfl
      exact ⟨SymbolicDynamics.FullShift.shift k x, hx.shift k, by simp [shift_apply]⟩
  · intro hker
    choose x hxker using hker
    obtain ⟨x₀, hx₀⟩ := nonempty_pullbackKernel hf v
    obtain ⟨x_sol, hx_sol, _⟩ := (mem_pullbackKernel_iff_exists_entireSolution hf).mp hx₀
    have huniq_pt : ∀ y : ℤ → X, IsEntireSolution f v y → y = x := by
      intro y hy
      ext k
      have hyk : y k ∈ pullbackKernel f (SymbolicDynamics.FullShift.shift k v) :=
        (mem_pullbackKernel_iff_exists_entireSolution hf).mpr
          ⟨SymbolicDynamics.FullShift.shift k y, hy.shift k, by simp [shift_apply]⟩
      rw [hxker k, Set.mem_singleton_iff] at hyk
      exact hyk
    have hxeq : x = x_sol := (huniq_pt x_sol hx_sol).symm
    refine ⟨x_sol, hx_sol, fun y hy ↦ (huniq_pt y hy).trans hxeq⟩

/-- One-step forward shift image of the pullback kernel:
$X_0(\sigma(\mathbf{v})) = f_{v[0]}(X_0(\mathbf{v}))$. -/
theorem pullbackKernel_shift_one {X U : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [CompactSpace X] [T2Space X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) :
    pullbackKernel f (SymbolicDynamics.FullShift.shift (1 : ℤ) v) =
      fiberMap f (v 0) '' pullbackKernel f v := by
  ext y₀
  rw [mem_pullbackKernel_iff_exists_entireSolution hf, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : IsEntireSolution f v (SymbolicDynamics.FullShift.shift (-1 : ℤ) z) := by
      simpa [← shift_add] using hz.shift (-1 : ℤ)
    refine ⟨SymbolicDynamics.FullShift.shift (-1 : ℤ) z 0,
      (mem_pullbackKernel_iff_exists_entireSolution hf).mpr ⟨_, hz', rfl⟩, ?_⟩
    have hstep := hz' 0
    simp only [zero_add, shift_apply] at hstep
    simpa [fiberMap_apply, shift_apply] using hstep.symm
  · rintro ⟨x₀, hx₀, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_pullbackKernel_iff_exists_entireSolution hf).mp hx₀
    refine ⟨SymbolicDynamics.FullShift.shift (1 : ℤ) x, hx.shift (1 : ℤ), ?_⟩
    simp only [shift_apply, add_zero, fiberMap_apply]
    exact hx 0

/-- Nonnegative shift image of the pullback kernel:
$X_0(\sigma^d(\mathbf{v})) = \Phi_{d, \mathbf{v}}(X_0(\mathbf{v}))$ for $d \in \mathbb{N}$. -/
theorem pullbackKernel_shift_nat {X U : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [CompactSpace X] [T2Space X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) (v : ℤ → U) (d : ℕ) :
    pullbackKernel f (SymbolicDynamics.FullShift.shift (d : ℤ) v) =
      cocycle f d v '' pullbackKernel f v := by
  induction d with
  | zero =>
    ext y₀
    simp
  | succ d ih =>
    have hsh : SymbolicDynamics.FullShift.shift ((d + 1 : ℕ) : ℤ) v =
        SymbolicDynamics.FullShift.shift (1 : ℤ)
          (SymbolicDynamics.FullShift.shift (d : ℤ) v) := by
      rw [← shift_add]
      congr 1
    rw [hsh, pullbackKernel_shift_one hf, ih, ← Set.image_image]
    ext y₀
    simp [shift_apply, fiberMap_apply, cocycle_succ]

/-- For a periodic input sequence $\sigma^p(\mathbf{v}) = \mathbf{v}$ ($p > 0$), $X_0(\mathbf{v})$
being a singleton is equivalent to the Echo State Property. -/
theorem hasEchoStateProperty_iff_pullbackKernel_singleton_of_periodic {X U : Type*}
    [TopologicalSpace U] [MetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f)) {v : ℤ → U}
    (hper : ∃ p : ℕ, 0 < p ∧ SymbolicDynamics.FullShift.shift (p : ℤ) v = v) :
    HasEchoStateProperty f v ↔ ∃ x₀ : X, pullbackKernel f v = {x₀} := by
  rw [hasEchoStateProperty_iff_forall_pullbackKernel_singleton hf v]
  constructor
  · intro hall
    simpa using hall 0
  · rintro ⟨x₀, hker⟩ k
    obtain ⟨p, hp, hv⟩ := hper
    have hmul : ∀ m : ℕ, SymbolicDynamics.FullShift.shift ((m * p : ℕ) : ℤ) v = v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hidx : (((m + 1) * p : ℕ) : ℤ) = (p : ℤ) + ((m * p : ℕ) : ℤ) := by
          push_cast; ring
        rw [hidx, shift_add, hv, ih]
    let m : ℕ := (-k).toNat + 1
    have hle : -((m * p : ℕ) : ℤ) ≤ k := by
      have hm1 : (-k).toNat + 1 ≤ ((-k).toNat + 1) * p := Nat.le_mul_of_pos_right _ hp
      have hm2 : (-k).toNat + 1 ≤ m * p := hm1
      omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = (d : ℤ) + -((m * p : ℕ) : ℤ) :=
      ⟨(k + ((m * p : ℕ) : ℤ)).toNat, by omega⟩
    have hneg : SymbolicDynamics.FullShift.shift (-((m * p : ℕ) : ℤ)) v = v := by
      calc
        SymbolicDynamics.FullShift.shift (-((m * p : ℕ) : ℤ)) v
            = SymbolicDynamics.FullShift.shift (-((m * p : ℕ) : ℤ))
                (SymbolicDynamics.FullShift.shift ((m * p : ℕ) : ℤ) v) := by rw [hmul m]
        _ = v := by rw [← shift_add, add_neg_cancel, shift_zero]
    have hshk : SymbolicDynamics.FullShift.shift k v =
        SymbolicDynamics.FullShift.shift (d : ℤ) v := by
      rw [hd, add_comm (d : ℤ), shift_add, hneg]
    refine ⟨cocycle f d v x₀, ?_⟩
    rw [hshk, pullbackKernel_shift_nat hf v d, hker, Set.image_singleton]

/-- When every fiber map $f_a$ is injective, $X_0(\mathbf{v})$ being a singleton already implies
the Echo State Property. -/
theorem hasEchoStateProperty_iff_pullbackKernel_singleton_of_injective {X U : Type*}
    [TopologicalSpace U] [MetricSpace X] [Nonempty X] [CompactSpace X]
    {f : X → U → X} (hf : Continuous (Function.uncurry f))
    (hinj : ∀ a : U, Function.Injective (fiberMap f a)) (v : ℤ → U) :
    HasEchoStateProperty f v ↔ ∃ x₀ : X, pullbackKernel f v = {x₀} := by
  rw [hasEchoStateProperty_iff_existsUnique_entireSolution hf v]
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x 0, ?_⟩
    ext y₀
    rw [mem_pullbackKernel_iff_exists_entireSolution hf, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact congrFun (huniq z hz) 0
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  · rintro ⟨x₀, hker⟩
    have hx₀ : x₀ ∈ pullbackKernel f v := by simp [hker]
    obtain ⟨x, hx, hx0⟩ := (mem_pullbackKernel_iff_exists_entireSolution hf).mp hx₀
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    have hy0 : y 0 = x 0 := by
      have hymem : y 0 ∈ pullbackKernel f v :=
        (mem_pullbackKernel_iff_exists_entireSolution hf).mpr ⟨y, hy, rfl⟩
      rw [hker, Set.mem_singleton_iff] at hymem
      exact hymem.trans hx0.symm
    ext k
    rcases le_total 0 k with hk | hk
    · exact hy.eq_of_eq_at hx hy0 hk
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      clear hk
      induction n with
      | zero => simpa using hy0
      | succ n ih =>
        have hyn : y (-(n : ℤ)) =
            fiberMap f (v (-((n + 1 : ℕ) : ℤ))) (y (-((n + 1 : ℕ) : ℤ))) := by
          have h := hy (-((n + 1 : ℕ) : ℤ))
          have hidx : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
          rwa [hidx] at h
        have hxn : x (-(n : ℤ)) =
            fiberMap f (v (-((n + 1 : ℕ) : ℤ))) (x (-((n + 1 : ℕ) : ℤ))) := by
          have h := hx (-((n + 1 : ℕ) : ℤ))
          have hidx : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
          rwa [hidx] at h
        exact hinj _ (hyn.symm.trans (ih.trans hxn))

end EchoStateProperty

/-! ### Uniformly attracting entire solutions and echo index -/

section EchoIndex

/-- A family of subsets `S : ℤ → Set X` is *uniformly pullback attracted* to a trajectory
`x : ℤ → X` under input `v` if for every $\delta > 0$ there exists $N \in \mathbb{N}$ such that
for all $k \in \mathbb{Z}$, $n \ge N$, and $y \in S(k - n)$,
$d(\Phi_{n, \sigma^{k-n}(\mathbf{v})}(y), x[k]) < \delta$. -/
def IsPullbackAttractedTo {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) (S : ℤ → Set X) : Prop :=
  ∀ δ > 0, ∃ N : ℕ, ∀ (k : ℤ) (n : ℕ), N ≤ n → ∀ y ∈ S (k - (n : ℤ)),
    dist (cocycle f n (SymbolicDynamics.FullShift.shift (k - (n : ℤ)) v) y) (x k) < δ

/-- Definitional expansion of `IsPullbackAttractedTo`. -/
theorem isPullbackAttractedTo_def {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) (S : ℤ → Set X) :
    IsPullbackAttractedTo f v x S ↔
      ∀ δ > 0, ∃ N : ℕ, ∀ (k : ℤ) (n : ℕ), N ≤ n → ∀ y ∈ S (k - (n : ℤ)),
        dist (cocycle f n (SymbolicDynamics.FullShift.shift (k - (n : ℤ)) v) y) (x k) < δ :=
  Iff.rfl

/-- Shift equivariance of uniform pullback attraction. -/
theorem IsPullbackAttractedTo.shift {X U : Type*} [PseudoMetricSpace X]
    {f : X → U → X} {v : ℤ → U} {x : ℤ → X} {S : ℤ → Set X}
    (h : IsPullbackAttractedTo f v x S) (m : ℤ) :
    IsPullbackAttractedTo f (SymbolicDynamics.FullShift.shift m v)
      (SymbolicDynamics.FullShift.shift m x) (fun k ↦ S (m + k)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun k n hn y hy ↦ ?_⟩
  dsimp only at hy
  have hidx : m + (k - (n : ℤ)) = (m + k) - (n : ℤ) := by omega
  rw [hidx] at hy
  have hsh : SymbolicDynamics.FullShift.shift (k - (n : ℤ))
      (SymbolicDynamics.FullShift.shift m v) =
      SymbolicDynamics.FullShift.shift ((m + k) - (n : ℤ)) v := by
    rw [← shift_add]
    congr 1
  rw [hsh]
  simpa [shift_apply] using hN (m + k) n hn y hy

/-- If a point $y$ lies in both uniformly pullback-attracted sets $S_1(k)$ and $S_2(k)$, then
$d(x_1(k + n), x_2(k + n)) \to 0$ as $n \to \infty$. -/
theorem IsPullbackAttractedTo.tendsto_dist_of_mem_inter {X U : Type*} [PseudoMetricSpace X]
    {f : X → U → X} {v : ℤ → U} {x₁ x₂ : ℤ → X} {S₁ S₂ : ℤ → Set X}
    (h₁ : IsPullbackAttractedTo f v x₁ S₁) (h₂ : IsPullbackAttractedTo f v x₂ S₂)
    {k : ℤ} {y : X} (hy₁ : y ∈ S₁ k) (hy₂ : y ∈ S₂ k) :
    Filter.Tendsto (fun n : ℕ ↦ dist (x₁ (k + (n : ℤ))) (x₂ (k + (n : ℤ))))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hidx : (k + (n : ℤ)) - (n : ℤ) = k := add_sub_cancel_right k (n : ℤ)
  have d₁ : dist (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) (x₁ (k + (n : ℤ))) <
      ε / 2 := by
    have h := hN₁ (k + (n : ℤ)) n (le_trans (le_max_left N₁ N₂) hn) y (by rwa [hidx])
    rwa [hidx] at h
  have d₂ : dist (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) (x₂ (k + (n : ℤ))) <
      ε / 2 := by
    have h := hN₂ (k + (n : ℤ)) n (le_trans (le_max_right N₁ N₂) hn) y (by rwa [hidx])
    rwa [hidx] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  calc
    dist (x₁ (k + (n : ℤ))) (x₂ (k + (n : ℤ)))
        ≤ dist (x₁ (k + (n : ℤ))) (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) +
          dist (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) (x₂ (k + (n : ℤ))) :=
        dist_triangle _ _ _
    _ = dist (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) (x₁ (k + (n : ℤ))) +
          dist (cocycle f n (SymbolicDynamics.FullShift.shift k v) y) (x₂ (k + (n : ℤ))) := by
        rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add d₁ d₂
    _ = ε := add_halves ε

/-- An entire solution `x` is a *uniformly attracting entire solution (UAES)* for input `v` if
there exists $\varepsilon > 0$ such that `x` uniformly pullback attracts the $\varepsilon$-balls
$B_\varepsilon(x[k - n])$ across all $k \in \mathbb{Z}$ as $n \to \infty$. -/
def IsUAES {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) : Prop :=
  IsEntireSolution f v x ∧ ∃ ε > 0, IsPullbackAttractedTo f v x (fun k ↦ Metric.ball (x k) ε)

/-- Definitional expansion of `IsUAES`. -/
theorem isUAES_def {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsUAES f v x ↔
      IsEntireSolution f v x ∧
        ∃ ε > 0, IsPullbackAttractedTo f v x (fun k ↦ Metric.ball (x k) ε) := Iff.rfl

@[simp, grind =]
theorem isUAES_iff {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) :
    IsUAES f v x ↔
      IsEntireSolution f v x ∧
        ∃ ε > 0, IsPullbackAttractedTo f v x (fun k ↦ Metric.ball (x k) ε) := Iff.rfl

/-- Shift equivariance of `IsUAES`. -/
theorem IsUAES.shift {X U : Type*} [PseudoMetricSpace X]
    {f : X → U → X} {v : ℤ → U} {x : ℤ → X} (hx : IsUAES f v x) (m : ℤ) :
    IsUAES f (SymbolicDynamics.FullShift.shift m v) (SymbolicDynamics.FullShift.shift m x) := by
  obtain ⟨hsol, ε, hε, hatt⟩ := hx
  refine ⟨hsol.shift m, ε, hε, ?_⟩
  simpa [shift_apply] using hatt.shift m

/-- Equivalence between `IsUAES` under shifted input and shifted trajectory. -/
theorem isUAES_shift_iff {X U : Type*} [PseudoMetricSpace X]
    (f : X → U → X) (v : ℤ → U) (x : ℤ → X) (m : ℤ) :
    IsUAES f (SymbolicDynamics.FullShift.shift m v) x ↔
      IsUAES f v (SymbolicDynamics.FullShift.shift (-m) x) := by
  constructor
  · intro h
    have h' := h.shift (-m)
    simpa [← shift_add] using h'
  · intro h
    have h' := h.shift m
    simpa [← shift_add] using h'

/-- A finite family `xs : Fin m → ℤ → X` of pairwise distinct UAESs witnesses an *echo index
decomposition* of size `m` for input `v` with respect to measure `μ` if there exist basin families
`S : Fin m → ℤ → Set X` uniformly pullback attracted to `xs i` that cover $X$ up to a
$\mu$-null set at every time $k \in \mathbb{Z}$. -/
def IsEchoIndexFamily {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U)
    (m : ℕ) (xs : Fin m → ℤ → X) : Prop :=
  Function.Injective xs ∧
    (∀ i : Fin m, IsUAES f v (xs i)) ∧
    ∃ S : Fin m → ℤ → Set X,
      (∀ i : Fin m, IsPullbackAttractedTo f v (xs i) (S i)) ∧
      (∀ k : ℤ, μ (Set.univ \ ⋃ i : Fin m, S i k) = 0)

/-- Definitional expansion of `IsEchoIndexFamily`. -/
theorem isEchoIndexFamily_def {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U)
    (m : ℕ) (xs : Fin m → ℤ → X) :
    IsEchoIndexFamily f μ v m xs ↔
      Function.Injective xs ∧
        (∀ i : Fin m, IsUAES f v (xs i)) ∧
        ∃ S : Fin m → ℤ → Set X,
          (∀ i : Fin m, IsPullbackAttractedTo f v (xs i) (S i)) ∧
          (∀ k : ℤ, μ (Set.univ \ ⋃ i : Fin m, S i k) = 0) := Iff.rfl

/-- The *echo index* $\mathcal{I}(\mathbf{v}) \in \mathbb{N} \cup \{\infty\}$ (`WithTop ℕ`) of
input sequence `v` with respect to measure `μ`, defined as the infimum of cardinalities $m$ of
UAES families covering almost all of the state space in uniform pullback attraction (and $\top$
when no finite family suffices). -/
def echoIndex {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U) : WithTop ℕ :=
  sInf {n : WithTop ℕ | ∃ (m : ℕ) (xs : Fin m → ℤ → X),
    n = (m : WithTop ℕ) ∧ IsEchoIndexFamily f μ v m xs}

/-- Definitional expansion of `echoIndex`. -/
theorem echoIndex_def {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U) :
    echoIndex f μ v =
      sInf {n : WithTop ℕ | ∃ (m : ℕ) (xs : Fin m → ℤ → X),
        n = (m : WithTop ℕ) ∧ IsEchoIndexFamily f μ v m xs} := rfl

/-- Upper bound $\mathcal{I}(\mathbf{v}) \le m$ from a witnessing decomposition of size $m$. -/
theorem echoIndex_le_of_isEchoIndexFamily {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → U → X} {μ : MeasureTheory.Measure X} {v : ℤ → U}
    {m : ℕ} {xs : Fin m → ℤ → X} (h : IsEchoIndexFamily f μ v m xs) :
    echoIndex f μ v ≤ (m : WithTop ℕ) :=
  sInf_le ⟨m, xs, rfl, h⟩

private lemma isEchoIndexFamily_shift_iff {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U) (r : ℤ)
    (m : ℕ) (xs : Fin m → ℤ → X) :
    IsEchoIndexFamily f μ (SymbolicDynamics.FullShift.shift r v) m xs ↔
      IsEchoIndexFamily f μ v m (fun i ↦ SymbolicDynamics.FullShift.shift (-r) (xs i)) := by
  constructor
  · rintro ⟨hinj, huaes, S, hatt, hcov⟩
    refine ⟨?_, ?_, fun i k ↦ S i (-r + k), ?_, ?_⟩
    · intro i j hij
      apply hinj
      ext k
      have hk := congrFun hij (r + k)
      simp only [shift_apply] at hk
      have hidx : -r + (r + k) = k := by omega
      rwa [hidx] at hk
    · intro i
      exact (isUAES_shift_iff f v (xs i) r).mp (huaes i)
    · intro i
      have hsh := (hatt i).shift (-r)
      have hshv : SymbolicDynamics.FullShift.shift (-r)
          (SymbolicDynamics.FullShift.shift r v) = v := by
        rw [← shift_add, add_neg_cancel, shift_zero]
      rwa [hshv] at hsh
    · intro k
      exact hcov (-r + k)
  · rintro ⟨hinj, huaes, S, hatt, hcov⟩
    refine ⟨?_, ?_, fun i k ↦ S i (r + k), ?_, ?_⟩
    · intro i j hij
      apply hinj
      ext k
      exact congrFun hij (-r + k)
    · intro i
      exact (isUAES_shift_iff f v (xs i) r).mpr (huaes i)
    · intro i
      have hsh := (hatt i).shift r
      have hshx : SymbolicDynamics.FullShift.shift r
          (SymbolicDynamics.FullShift.shift (-r) (xs i)) = xs i := by
        rw [← shift_add, neg_add_cancel, shift_zero]
      rwa [hshx] at hsh
    · intro k
      exact hcov (r + k)

/-- Shift invariance of the echo index:
$\mathcal{I}(\sigma^r(\mathbf{v})) = \mathcal{I}(\mathbf{v})$ for all $r \in \mathbb{Z}$. -/
theorem echoIndex_shift {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (v : ℤ → U) (r : ℤ) :
    echoIndex f μ (SymbolicDynamics.FullShift.shift r v) = echoIndex f μ v := by
  simp only [echoIndex_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, xs, rfl, h⟩
    exact ⟨m, fun i ↦ SymbolicDynamics.FullShift.shift (-r) (xs i), rfl,
      (isEchoIndexFamily_shift_iff f μ v r m xs).mp h⟩
  · rintro ⟨m, ys, rfl, h⟩
    refine ⟨m, fun i ↦ SymbolicDynamics.FullShift.shift r (ys i), rfl, ?_⟩
    rw [isEchoIndexFamily_shift_iff]
    have hys : (fun i ↦ SymbolicDynamics.FullShift.shift (-r)
        (SymbolicDynamics.FullShift.shift r (ys i))) = ys := by
      ext i k
      simp [shift_apply]
    rwa [hys]

private lemma exists_common_distinct_time {X U : Type*} {f : X → U → X} {v : ℤ → U}
    {E : ℕ} (hE : 2 ≤ E) {xs : Fin E → ℤ → X}
    (hinj : Function.Injective xs) (hsol : ∀ i : Fin E, IsEntireSolution f v (xs i)) :
    ∃ k₀ : ℤ, ∀ i₁ i₂ : Fin E, i₁ ≠ i₂ → xs i₁ k₀ ≠ xs i₂ k₀ := by
  let P := {p : Fin E × Fin E // p.1 ≠ p.2}
  have hpair : ∀ p : P, ∃ k : ℤ, xs p.1.1 k ≠ xs p.1.2 k := fun p ↦
    Function.ne_iff.mp (hinj.ne p.2)
  choose k_of hk_of using hpair
  let S : Finset ℤ := Finset.univ.image k_of
  have hne01 : (⟨0, by omega⟩ : Fin E) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hSne : S.Nonempty := ⟨k_of ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hne01⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨S.min' hSne, fun i₁ i₂ hne heq ↦ ?_⟩
  let p : P := ⟨(i₁, i₂), hne⟩
  have hle : S.min' hSne ≤ k_of p :=
    Finset.min'_le S (k_of p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  exact hk_of p ((hsol i₁).eq_of_eq_at (hsol i₂) heq hle)

private lemma card_uaes_le_of_isEchoIndexFamily {X U : Type*}
    [MetricSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    {f : X → U → X} {v : ℤ → U} {E : ℕ} {xs : Fin E → ℤ → X}
    (hinj : Function.Injective xs) (huaes : ∀ i : Fin E, IsUAES f v (xs i))
    {m : ℕ} {ys : Fin m → ℤ → X} (hys : IsEchoIndexFamily f μ v m ys) :
    E ≤ m := by
  by_cases hE0 : E = 0
  · subst hE0; exact Nat.zero_le m
  by_cases hE1 : E = 1
  · subst hE1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨_, _, S, _, hcov⟩ := hys
      obtain ⟨_, ε, hε, _⟩ := huaes ⟨0, Nat.zero_lt_one⟩
      have huniv : μ Set.univ = 0 := by
        simpa using hcov 0
      have hpos : 0 < μ (Metric.ball (xs ⟨0, Nat.zero_lt_one⟩ 0) ε) :=
        Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hε)
      have hle0 : μ (Metric.ball (xs ⟨0, Nat.zero_lt_one⟩ 0) ε) ≤ 0 :=
        huniv ▸ MeasureTheory.measure_mono (Set.subset_univ _)
      exact False.elim (lt_irrefl 0 (lt_of_lt_of_le hpos hle0))
    · exact hm
  have hE2 : 2 ≤ E := by omega
  obtain ⟨k₀, hk₀⟩ := exists_common_distinct_time hE2 hinj fun i ↦ (huaes i).1
  let pairs := Finset.univ.filter (fun p : Fin E × Fin E ↦ p.1 ≠ p.2)
  have hne01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ pairs := by
    simp [pairs, Fin.ext_iff]
  let dists := pairs.image (fun p ↦ dist (xs p.1 k₀) (xs p.2 k₀))
  have hdne : dists.Nonempty := ⟨_, Finset.mem_image_of_mem _ hne01⟩
  let d := dists.min' hdne
  have hd_pos : 0 < d := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [dists, pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨p, hne, rfl⟩
    exact dist_pos.mpr (hk₀ p.1 p.2 hne)
  have hd_le : ∀ i₁ i₂ : Fin E, i₁ ≠ i₂ → d ≤ dist (xs i₁ k₀) (xs i₂ k₀) := by
    intro i₁ i₂ hne
    change dists.min' hdne ≤ dist (xs i₁ k₀) (xs i₂ k₀)
    have hmem : (i₁, i₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩
    exact Finset.min'_le dists _ (Finset.mem_image_of_mem _ hmem)
  obtain ⟨_, _, S, hS_att, hS_cov⟩ := hys
  have hball_attr : ∀ i : Fin E, ∃ ε > 0, ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ y ∈ Metric.ball (xs i (k₀ - (n : ℤ))) ε,
        dist (cocycle f n (SymbolicDynamics.FullShift.shift (k₀ - (n : ℤ)) v) y) (xs i k₀) <
          d / 4 := by
    intro i
    obtain ⟨_, ε, hε, hatt⟩ := huaes i
    obtain ⟨N, hN⟩ := hatt (d / 4) (by linarith)
    exact ⟨ε, hε, N, fun n hn y hy ↦ hN k₀ n hn y hy⟩
  choose ε hε N_x hN_x using hball_attr
  have hS_attr : ∀ j : Fin m, ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ y ∈ S j (k₀ - (n : ℤ)),
        dist (cocycle f n (SymbolicDynamics.FullShift.shift (k₀ - (n : ℤ)) v) y) (ys j k₀) <
          d / 4 := by
    intro j
    obtain ⟨N, hN⟩ := hS_att j (d / 4) (by linarith)
    exact ⟨N, fun n hn y hy ↦ hN k₀ n hn y hy⟩
  choose N_y hN_y using hS_attr
  let N : ℕ := max (Finset.univ.sup N_x) (Finset.univ.sup N_y)
  let k₁ : ℤ := k₀ - (N : ℤ)
  have hpick : ∀ i : Fin E, ∃ (j : Fin m) (y : X),
      y ∈ Metric.ball (xs i k₁) (ε i) ∧ y ∈ S j k₁ := by
    intro i
    let B := Metric.ball (xs i k₁) (ε i)
    have hBpos : 0 < μ B := Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (hε i))
    have hdiff0 : μ (B \ ⋃ j : Fin m, S j k₁) = 0 :=
      MeasureTheory.measure_mono_null
        (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) (hS_cov k₁)
    have hnonempty : (B ∩ ⋃ j : Fin m, S j k₁).Nonempty := by
      by_contra! hemp
      have hsub : B ⊆ B \ ⋃ j : Fin m, S j k₁ := by
        intro y hyB
        refine ⟨hyB, fun hyU ↦ ?_⟩
        exact Set.notMem_empty y (hemp ▸ ⟨hyB, hyU⟩)
      have hB0 : μ B = 0 := MeasureTheory.measure_mono_null hsub hdiff0
      exact lt_irrefl 0 (hB0 ▸ hBpos)
    obtain ⟨y, hyB, hyU⟩ := hnonempty
    obtain ⟨j, hyS⟩ := Set.mem_iUnion.mp hyU
    exact ⟨j, y, hyB, hyS⟩
  choose j_of y_of hyB_of hyS_of using hpick
  have hj_inj : Function.Injective j_of := by
    intro i₁ i₂ hjeq
    by_contra! hne
    have hNx₁ : N_x i₁ ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i₁)) (le_max_left _ _)
    have hNx₂ : N_x i₂ ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i₂)) (le_max_left _ _)
    have hNy₁ : N_y (j_of i₁) ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_univ (j_of i₁))) (le_max_right _ _)
    have h1x : dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁))
        (xs i₁ k₀) < d / 4 := hN_x i₁ N hNx₁ (y_of i₁) (hyB_of i₁)
    have h1y : dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁))
        (ys (j_of i₁) k₀) < d / 4 := hN_y (j_of i₁) N hNy₁ (y_of i₁) (hyS_of i₁)
    have h2x : dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂))
        (xs i₂ k₀) < d / 4 := hN_x i₂ N hNx₂ (y_of i₂) (hyB_of i₂)
    have h2y : dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂))
        (ys (j_of i₁) k₀) < d / 4 := by
      rw [hjeq]
      exact hN_y (j_of i₂) N (hjeq ▸ hNy₁) (y_of i₂) (hyS_of i₂)
    have hd1 : dist (xs i₁ k₀) (ys (j_of i₁) k₀) < d / 2 := by
      calc
        dist (xs i₁ k₀) (ys (j_of i₁) k₀)
            ≤ dist (xs i₁ k₀) (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁)) +
              dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁))
                (ys (j_of i₁) k₀) := dist_triangle _ _ _
        _ = dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁)) (xs i₁ k₀) +
              dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₁))
                (ys (j_of i₁) k₀) := by rw [dist_comm]
        _ < d / 4 + d / 4 := add_lt_add h1x h1y
        _ = d / 2 := by ring
    have hd2 : dist (ys (j_of i₁) k₀) (xs i₂ k₀) < d / 2 := by
      calc
        dist (ys (j_of i₁) k₀) (xs i₂ k₀)
            ≤ dist (ys (j_of i₁) k₀)
                (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂)) +
              dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂))
                (xs i₂ k₀) := dist_triangle _ _ _
        _ = dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂))
                (ys (j_of i₁) k₀) +
              dist (cocycle f N (SymbolicDynamics.FullShift.shift k₁ v) (y_of i₂))
                (xs i₂ k₀) := by rw [dist_comm]
        _ < d / 4 + d / 4 := add_lt_add h2y h2x
        _ = d / 2 := by ring
    have hlt : dist (xs i₁ k₀) (xs i₂ k₀) < d := by
      calc
        dist (xs i₁ k₀) (xs i₂ k₀)
            ≤ dist (xs i₁ k₀) (ys (j_of i₁) k₀) + dist (ys (j_of i₁) k₀) (xs i₂ k₀) :=
            dist_triangle _ _ _
        _ < d / 2 + d / 2 := add_lt_add hd1 hd2
        _ = d := add_halves d
    linarith [hd_le i₁ i₂ hne]
  simpa using Fintype.card_le_of_injective j_of hj_inj

/-- Lower bound on the echo index from pairwise distinct UAESs: if `xs : Fin E → ℤ → X` are
$E$ pairwise distinct UAESs for `v` and every nonempty open set has positive $\mu$-measure, then
$E \le \mathcal{I}(\mathbf{v})$. -/
theorem le_echoIndex_of_card_uaes {X U : Type*}
    [MetricSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    {f : X → U → X} {v : ℤ → U} {E : ℕ} {xs : Fin E → ℤ → X}
    (hinj : Function.Injective xs) (huaes : ∀ i : Fin E, IsUAES f v (xs i)) :
    (E : WithTop ℕ) ≤ echoIndex f μ v := by
  apply le_sInf
  rintro n ⟨m, ys, rfl, hys⟩
  exact Nat.cast_le.mpr (card_uaes_le_of_isEchoIndexFamily hinj huaes hys)

/-- Infinite echo index criterion: if input `v` admits infinitely many distinct UAESs and every
nonempty open set has positive $\mu$-measure, then $\mathcal{I}(\mathbf{v}) = \top$. -/
theorem echoIndex_eq_top_of_infinite_uaes {X U : Type*}
    [MetricSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    {f : X → U → X} {v : ℤ → U}
    (hinf : Set.Infinite {x : ℤ → X | IsUAES f v x}) :
    echoIndex f μ v = ⊤ := by
  rw [eq_top_iff]
  by_contra! hlt
  rcases WithTop.lt_top_iff_ne_top.mp hlt with hne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (m + 1)
  let e : S ≃ Fin (m + 1) := S.equivFinOfCardEq hS_card
  let xs : Fin (m + 1) → ℤ → X := fun i ↦ (e.symm i).1
  have hinj : Function.Injective xs := fun i j hij ↦
    e.symm.injective (Subtype.ext hij)
  have huaes : ∀ i : Fin (m + 1), IsUAES f v (xs i) := fun i ↦
    hS_sub (e.symm i).2
  have hle := le_echoIndex_of_card_uaes (μ := μ) hinj huaes
  rw [← hm] at hle
  exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)

/-- A subset $\mathcal{V} \subseteq U^{\mathbb{Z}}$ of input sequences has *consistent echo*
$n \in \mathbb{N} \cup \{\infty\}$ if $\mathcal{I}(\mathbf{v}) = n$ for every
$\mathbf{v} \in \mathcal{V}$. -/
def HasConsistentEcho {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (𝒱 : Set (ℤ → U)) (n : WithTop ℕ) : Prop :=
  ∀ v ∈ 𝒱, echoIndex f μ v = n

/-- Definitional expansion of `HasConsistentEcho`. -/
theorem hasConsistentEcho_def {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (𝒱 : Set (ℤ → U)) (n : WithTop ℕ) :
    HasConsistentEcho f μ 𝒱 n ↔ ∀ v ∈ 𝒱, echoIndex f μ v = n := Iff.rfl

@[simp, grind =]
theorem hasConsistentEcho_iff {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → U → X) (μ : MeasureTheory.Measure X) (𝒱 : Set (ℤ → U)) (n : WithTop ℕ) :
    HasConsistentEcho f μ 𝒱 n ↔ ∀ v ∈ 𝒱, echoIndex f μ v = n := Iff.rfl

/-- On a strongly shift-invariant set with consistent echo $n$, every shift translate of
$\mathbf{v} \in \mathcal{V}$ also has echo index $n$. -/
theorem HasConsistentEcho.shift_mem {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → U → X} {μ : MeasureTheory.Measure X} {𝒱 : Set (ℤ → U)} {n : WithTop ℕ}
    (h : HasConsistentEcho f μ 𝒱 n) {v : ℤ → U} (hv : v ∈ 𝒱) (k : ℤ) :
    echoIndex f μ (SymbolicDynamics.FullShift.shift k v) = n := by
  rw [echoIndex_shift]
  exact h v hv

end EchoIndex

end Papers.arxiv_2309_04728
