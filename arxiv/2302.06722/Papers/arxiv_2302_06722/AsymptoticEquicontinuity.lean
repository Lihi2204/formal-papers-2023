module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, Thomas Ransford,
   "Asymptotically equicontinuous sequences of operators and a Banach-Steinhaus type theorem",
   arXiv:2302.06722, https://arxiv.org/abs/2302.06722v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AsymptoticEquicontinuity
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Asymptotic Equicontinuity and General Banach–Steinhaus Theorem on TVS

This module formalizes Section 2 (*Asymptotic equicontinuity*) and Section 3 (*Concluding remarks*)
of Mashreghi and Ransford, *Asymptotically equicontinuous sequences of operators and a
Banach–Steinhaus type theorem* (`arXiv:2302.06722`).

## Main declarations

* `Papers.arxiv_2302_06722.liminfSeq`, `Papers.arxiv_2302_06722.liminfNet`: set-theoretic lower
  limits for sequences and directed nets of subsets.
* `Papers.arxiv_2302_06722.IsAsymptoticallyEquicontinuousSeq`: asymptotic equicontinuity for
  sequences of continuous linear operators between topological vector spaces, together with its
  neighborhood characterization, equicontinuity comparison, and Banach-space equivalence.
* `Papers.arxiv_2302_06722.IsAsymptoticallyEquicontinuousSeq.add`: closure of asymptotically
  equicontinuous sequences of continuous linear operators under pointwise addition.
* `Papers.arxiv_2302_06722.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq`:
  pointwise convergence of a sequence of continuous linear maps between topological vector spaces
  everywhere is equivalent to pointwise convergence on a dense subset together with asymptotic
  equicontinuity.
* `Papers.arxiv_2302_06722.IsAsymptoticallyEquicontinuousNet`,
  `Papers.arxiv_2302_06722.IsAsymptoticallyEquicontinuousNet.add`,
  `Papers.arxiv_2302_06722.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousNet`:
  extensions to nets indexed by nonempty directed preorders.

## Source correspondence

* `main.tex`:
  - Lines 189–191: `liminfSeq` (sequential set lower limit $\liminf_n F_n$).
  - Definition 2.1 (lines 193–203): `IsAsymptoticallyEquicontinuousSeq`,
    `isAsymptoticallyEquicontinuousSeq_iff_nhds`.
  - Lines 205–215: `isAsymptoticallyEquicontinuousSeq_of_equicontinuous`,
    `isAsymptoticallyEquicontinuousSeq_iff_bddAbove_norm`,
    `isAsymptoticallyEquicontinuousSeq_iff_equicontinuous`.
  - Theorem 2.2 (, lines 224–234):
    `tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq`.
  - Lemma 2.3 (, lines 238–254): `IsAsymptoticallyEquicontinuousSeq.add`.
  - Lines 305–307: `liminfNet` (net set lower limit $\liminf_\alpha F_\alpha$).
  - Definition 3.1 (lines 309–315): `IsAsymptoticallyEquicontinuousNet`.
  - Lemma 3.2 (lines 319–322): `IsAsymptoticallyEquicontinuousNet.add`.
  - Theorem 3.3 (lines 324–335):
    `tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousNet`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2302_06722

/-! ### 1. Sequential set lower limits and asymptotic equicontinuity -/

section Sequences

variable {X : Type*}

/-- The set-theoretic lower limit `liminf_n F_n` of a sequence of subsets `F : ℕ → Set X`,
consisting of all `x ∈ X` that belong to `F n` for all sufficiently large `n`. -/
def liminfSeq (F : ℕ → Set X) : Set X :=
  Filter.liminf F atTop

/-- Definitional unfolding of `liminfSeq`. -/
theorem liminfSeq_def (F : ℕ → Set X) : liminfSeq F = Filter.liminf F atTop := by
  rfl

/-- Membership in `liminfSeq F` means belonging to `F n` for all sufficiently large `n`. -/
@[simp]
theorem mem_liminfSeq_iff {F : ℕ → Set X} {x : X} :
    x ∈ liminfSeq F ↔ ∃ N : ℕ, ∀ n ≥ N, x ∈ F n := by
  rw [liminfSeq_def, Filter.mem_liminf_iff_eventually_mem, eventually_atTop]

end Sequences

section SeqOperators

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- A sequence `T : ℕ → X →L[𝕜] Y` of continuous `𝕜`-linear maps between topological vector spaces
is *asymptotically equicontinuous* if for every neighborhood `V` of `0` in `Y`, the lower limit
`liminf_n (T n ⁻¹' V)` is a neighborhood of `0` in `X`. -/
def IsAsymptoticallyEquicontinuousSeq (T : ℕ → X →L[𝕜] Y) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), liminfSeq (fun n ↦ T n ⁻¹' V) ∈ 𝓝 (0 : X)

/-- Definitional unfolding of `IsAsymptoticallyEquicontinuousSeq`. -/
theorem isAsymptoticallyEquicontinuousSeq_def (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq T ↔
      ∀ V ∈ 𝓝 (0 : Y), liminfSeq (fun n ↦ T n ⁻¹' V) ∈ 𝓝 (0 : X) := by
  rfl

/-- Equivalence between `IsAsymptoticallyEquicontinuousSeq` and the filter-based notion
`LocallyConvex.IsAsymptoticallyEquicontinuous` along `atTop`. -/
@[simp]
theorem isAsymptoticallyEquicontinuousSeq_iff_locallyConvex (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq T ↔
      LocallyConvex.IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop := by
  rfl

/-- Explicit neighborhood characterization of sequential asymptotic equicontinuity: for every
`0`-neighborhood `V` in `Y`, there is a `0`-neighborhood `U` in `X` such that every `x ∈ U`
satisfies `T n x ∈ V` for all sufficiently large `n`. -/
theorem isAsymptoticallyEquicontinuousSeq_iff_nhds (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq T ↔
      ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∃ N : ℕ, ∀ n ≥ N, T n x ∈ V := by
  rw [isAsymptoticallyEquicontinuousSeq_iff_locallyConvex]
  exact LocallyConvex.isAsymptoticallyEquicontinuous_atTop_nat_iff

/-- A constant sequence `(fun _ ↦ g)` of continuous linear maps is asymptotically
equicontinuous. -/
theorem isAsymptoticallyEquicontinuousSeq_const (g : X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq (fun _ : ℕ ↦ g) :=
  LocallyConvex.isAsymptoticallyEquicontinuous_const_clm g atTop

/-- Every family converging pointwise to `0` everywhere on `X` is asymptotically
equicontinuous. -/
theorem isAsymptoticallyEquicontinuousSeq_of_forall_tendsto_zero {T : ℕ → X →L[𝕜] Y}
    (h : ∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) :
    IsAsymptoticallyEquicontinuousSeq T :=
  LocallyConvex.isAsymptoticallyEquicontinuous_of_forall_tendsto_zero h

/-- Any sequence of continuous linear maps that is equicontinuous at `0` is asymptotically
equicontinuous. -/
theorem isAsymptoticallyEquicontinuousSeq_of_isEquicontinuousAtZero {T : ℕ → X →L[𝕜] Y}
    (h : LocallyConvex.IsEquicontinuousAtZero (fun n x ↦ T n x)) :
    IsAsymptoticallyEquicontinuousSeq T :=
  h.isAsymptoticallyEquicontinuous atTop

end SeqOperators

section SeqUniform

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y] [Module 𝕜 Y]

/-- Any equicontinuous sequence of continuous linear maps into a uniform topological vector space
is asymptotically equicontinuous. -/
theorem isAsymptoticallyEquicontinuousSeq_of_equicontinuous {T : ℕ → X →L[𝕜] Y}
    (h : Equicontinuous (fun n x ↦ T n x)) :
    IsAsymptoticallyEquicontinuousSeq T :=
  LocallyConvex.isAsymptoticallyEquicontinuous_of_equicontinuous (fun n ↦ map_zero (T n)) h atTop

end SeqUniform

section SeqNormed

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On normed spaces, an asymptotically equicontinuous sequence `T : ℕ → X →L[𝕜] Y` is
pointwise norm-bounded: `sup_n ‖T n x‖ < ∞` for every `x : X` (without requiring completeness). -/
theorem IsAsymptoticallyEquicontinuousSeq.pointwise_bddAbove_norm {T : ℕ → X →L[𝕜] Y}
    (h : IsAsymptoticallyEquicontinuousSeq T) (x : X) :
    BddAbove (Set.range fun n ↦ ‖T n x‖) :=
  ((isAsymptoticallyEquicontinuousSeq_iff_locallyConvex T).mp
    h).pointwise_bddAbove_norm_of_atTop x

end SeqNormed

section SeqBanach

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a Banach space `X`, a sequence `T : ℕ → X →L[𝕜] Y` is asymptotically equicontinuous if
and only if `sup_n ‖T n‖ < ∞`. -/
theorem isAsymptoticallyEquicontinuousSeq_iff_bddAbove_norm (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq T ↔ BddAbove (Set.range fun n ↦ ‖T n‖) :=
  LocallyConvex.isAsymptoticallyEquicontinuous_atTop_iff_bddAbove_norm T

/-- On a Banach space `X`, a sequence `T : ℕ → X →L[𝕜] Y` is asymptotically equicontinuous if
and only if it is equicontinuous. -/
theorem isAsymptoticallyEquicontinuousSeq_iff_equicontinuous (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousSeq T ↔ Equicontinuous (fun n (x : X) ↦ T n x) :=
  LocallyConvex.isAsymptoticallyEquicontinuous_atTop_iff_equicontinuous T

end SeqBanach

/-! ### 2. Addition lemma and main convergence theorem for sequences -/

section SeqAdd

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [ContinuousAdd Y]

/-- If `(S n)` and `(T n)` are asymptotically equicontinuous sequences of continuous linear maps
from `X` to `Y`, then their pointwise sum `(S n + T n)` is also asymptotically equicontinuous. -/
theorem IsAsymptoticallyEquicontinuousSeq.add {S T : ℕ → X →L[𝕜] Y}
    (hS : IsAsymptoticallyEquicontinuousSeq S) (hT : IsAsymptoticallyEquicontinuousSeq T) :
    IsAsymptoticallyEquicontinuousSeq (fun n ↦ S n + T n) := by
  rw [isAsymptoticallyEquicontinuousSeq_iff_locallyConvex] at hS hT ⊢
  simpa only [add_apply] using LocallyConvex.IsAsymptoticallyEquicontinuous.add hS hT

end SeqAdd

section SeqMain

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

/-- **Main convergence theorem for sequences of operators on topological vector spaces**:
for continuous linear maps `T : ℕ → X →L[𝕜] Y` and `g : X →L[𝕜] Y` and a dense subset `D ⊆ X`,
`T n x → g x` for every `x ∈ X` if and only if `T n x → g x` for every `x ∈ D` and `(T n)` is
asymptotically equicontinuous. -/
theorem tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq
    {D : Set X} (hD : Dense D) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 (g x))) ∧
        IsAsymptoticallyEquicontinuousSeq T :=
  LocallyConvex.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous hD T g

/-- Variant of the main sequential convergence theorem indexed explicitly over `n ≥ 1`. -/
theorem tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq_one_based
    {D : Set X} (hD : Dense D) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ T n.1 x) atTop (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ T n.1 x) atTop (𝓝 (g x))) ∧
        IsAsymptoticallyEquicontinuousSeq T := by
  have hshift : ∀ x : X,
      Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ T n.1 x) atTop (𝓝 (g x)) ↔
        Tendsto (fun n : ℕ ↦ T n x) atTop (𝓝 (g x)) := by
    intro x
    rw [tendsto_nhds, tendsto_nhds]
    constructor
    · intro h U hU hgU
      obtain ⟨⟨N, hN1⟩, hN⟩ := eventually_atTop.mp (h U hU hgU)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN ⟨n, hN1.trans hn⟩ hn⟩
    · intro h U hU hgU
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h U hU hgU)
      refine eventually_atTop.mpr ⟨⟨max N 1, le_max_right N 1⟩, fun n hn ↦ hN n.1 ?_⟩
      exact (le_max_left N 1).trans hn
  simp only [hshift]
  exact tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq hD T g

end SeqMain

/-! ### 3. Extension to nets indexed by a directed set -/

section NetsBasic

variable {ι : Type*} [Preorder ι]

/-- The set-theoretic lower limit `liminf_α F_α` of a net of subsets `F : ι → Set X` indexed by
a preorder `ι`. -/
def liminfNet {X : Type*} (F : ι → Set X) : Set X :=
  Filter.liminf F atTop

/-- Definitional unfolding of `liminfNet`. -/
theorem liminfNet_def {X : Type*} (F : ι → Set X) : liminfNet F = Filter.liminf F atTop := by
  rfl

/-- Membership in `liminfNet F` means belonging to `F α` for all `α ≥ α₀` for some `α₀ : ι`. -/
@[simp]
theorem mem_liminfNet_iff [IsDirected ι (· ≤ ·)] [Nonempty ι] {X : Type*}
    {F : ι → Set X} {x : X} :
    x ∈ liminfNet F ↔ ∃ α₀ : ι, ∀ α ≥ α₀, x ∈ F α := by
  rw [liminfNet_def, Filter.mem_liminf_iff_eventually_mem, eventually_atTop]

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- A net `T : ι → X →L[𝕜] Y` of continuous `𝕜`-linear maps indexed by a preorder `ι` is
*asymptotically equicontinuous* if for every `0`-neighborhood `V` in `Y`, `liminf_α (T α ⁻¹' V)` is
a `0`-neighborhood in `X`. -/
def IsAsymptoticallyEquicontinuousNet (T : ι → X →L[𝕜] Y) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), liminfNet (fun α ↦ T α ⁻¹' V) ∈ 𝓝 (0 : X)

/-- Definitional unfolding of `IsAsymptoticallyEquicontinuousNet`. -/
theorem isAsymptoticallyEquicontinuousNet_def (T : ι → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousNet T ↔
      ∀ V ∈ 𝓝 (0 : Y), liminfNet (fun α ↦ T α ⁻¹' V) ∈ 𝓝 (0 : X) := by
  rfl

/-- Equivalence between `IsAsymptoticallyEquicontinuousNet` and
`LocallyConvex.IsAsymptoticallyEquicontinuous` along `atTop`. -/
@[simp]
theorem isAsymptoticallyEquicontinuousNet_iff_locallyConvex (T : ι → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousNet T ↔
      LocallyConvex.IsAsymptoticallyEquicontinuous (fun α x ↦ T α x) atTop := by
  rfl

/-- Explicit directed-net neighborhood characterization of asymptotic equicontinuity on a
nonempty directed preorder. -/
theorem isAsymptoticallyEquicontinuousNet_iff_nhds [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (T : ι → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuousNet T ↔
      ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∃ α₀ : ι, ∀ α ≥ α₀, T α x ∈ V := by
  rw [isAsymptoticallyEquicontinuousNet_iff_locallyConvex]
  exact LocallyConvex.isAsymptoticallyEquicontinuous_atTop_directed_iff

end NetsBasic

section NetAdd

variable {ι 𝕜 X Y : Type*} [Preorder ι] [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [ContinuousAdd Y]

/-- If `(S α)` and `(T α)` are asymptotically equicontinuous nets of continuous linear maps from
`X` to `Y` indexed by the same preorder `ι`, then `(S α + T α)` is also asymptotically
equicontinuous. -/
theorem IsAsymptoticallyEquicontinuousNet.add {S T : ι → X →L[𝕜] Y}
    (hS : IsAsymptoticallyEquicontinuousNet S) (hT : IsAsymptoticallyEquicontinuousNet T) :
    IsAsymptoticallyEquicontinuousNet (fun α ↦ S α + T α) := by
  rw [isAsymptoticallyEquicontinuousNet_iff_locallyConvex] at hS hT ⊢
  simpa only [add_apply] using LocallyConvex.IsAsymptoticallyEquicontinuous.add hS hT

end NetAdd

section NetMain

variable {ι 𝕜 X Y : Type*} [Preorder ι] [Semiring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

/-- **Main convergence theorem for nets of operators on topological vector spaces**:
for a net `T : ι → X →L[𝕜] Y` of continuous linear maps indexed by a preorder `ι`, a continuous
linear map `g : X →L[𝕜] Y`, and a dense subset `D ⊆ X`, `T α x → g x` for every `x ∈ X` if and
only if `T α x → g x` for every `x ∈ D` and `(T α)` is asymptotically equicontinuous. -/
theorem tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousNet
    {D : Set X} (hD : Dense D) (T : ι → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun α ↦ T α x) atTop (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun α ↦ T α x) atTop (𝓝 (g x))) ∧
        IsAsymptoticallyEquicontinuousNet T :=
  LocallyConvex.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous hD T g

end NetMain

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for the sequential and directed-net
asymptotic equicontinuity convergence theorems on `ℝ`, using the proper dense subset `ℚ ⊂ ℝ`,
distinct rescaled identity operators `T n = (n + 1)⁻¹ • id` over `ℕ`, and distinct rescaled
identity operators `S s = (s.card + 1)⁻¹ • id` over the directed preorder `Finset ℕ`. -/
theorem witness_asymptoticEquicontinuousSeq_and_net :
    ∃ (D : Set ℝ) (T : ℕ → ℝ →L[ℝ] ℝ) (S : Finset ℕ → ℝ →L[ℝ] ℝ),
      Dense D ∧ D ≠ Set.univ ∧
        T 0 ≠ T 1 ∧ IsAsymptoticallyEquicontinuousSeq T ∧
        (∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) ∧
        (∀ x : ℝ, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) ∧
        S ∅ ≠ S {0} ∧ IsAsymptoticallyEquicontinuousNet S ∧
        (∀ x : ℝ, Tendsto (fun s ↦ S s x) atTop (𝓝 0)) := by
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let T : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
  let S : Finset ℕ → ℝ →L[ℝ] ℝ :=
    fun s ↦ ((1 : ℝ) / ((s.card : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
  have hD_dense : Dense D := Rat.denseRange_cast
  have hD_ne_univ : D ≠ Set.univ := by
    intro h
    have hmem : Real.sqrt 2 ∈ D := h ▸ Set.mem_univ _
    exact irrational_sqrt_two hmem
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hT_ne : T 0 ≠ T 1 := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, Nat.cast_zero, zero_add, div_one, Nat.cast_one] at h1
    norm_num at h1
  have hT_tendsto : ∀ x : ℝ, Tendsto (fun n ↦ T n x) atTop (𝓝 0) := by
    intro x
    have hmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) * x) atTop (𝓝 (0 * x)) :=
      h0.mul_const x
    rw [zero_mul] at hmul
    simpa only [T, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hmul
  have hT_ae : IsAsymptoticallyEquicontinuousSeq T :=
    isAsymptoticallyEquicontinuousSeq_of_forall_tendsto_zero hT_tendsto
  have hS_ne : S ∅ ≠ S {0} := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp only [S, Finset.card_empty, Nat.cast_zero, zero_add, div_one, Finset.card_singleton,
      Nat.cast_one, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
    norm_num at h1
  have hcard : Tendsto (Finset.card : Finset ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨Finset.range N, fun s hs ↦ by simpa using Finset.card_le_card hs⟩
  have hS_tendsto : ∀ x : ℝ, Tendsto (fun s ↦ S s x) atTop (𝓝 0) := by
    intro x
    have hmul : Tendsto (fun s : Finset ℕ ↦ ((1 : ℝ) / ((s.card : ℝ) + 1)) * x)
        atTop (𝓝 (0 * x)) :=
      (h0.comp hcard).mul_const x
    rw [zero_mul] at hmul
    simpa only [S, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hmul
  have hS_ae : IsAsymptoticallyEquicontinuousNet S :=
    LocallyConvex.isAsymptoticallyEquicontinuous_of_forall_tendsto_zero hS_tendsto
  exact ⟨D, T, S, hD_dense, hD_ne_univ, hT_ne, hT_ae,
    fun x _ ↦ hT_tendsto x, hT_tendsto, hS_ne, hS_ae, hS_tendsto⟩

end Witnesses

end Papers.arxiv_2302_06722
