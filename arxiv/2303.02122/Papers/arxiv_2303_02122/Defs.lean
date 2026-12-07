module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Martínez-Cervantes, Alejandro
   Poveda, "On the property (C) of Corson and other sequential properties of Banach spaces",
   arXiv:2303.02122v1, https://arxiv.org/abs/2303.02122v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127441. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.CorsonProperty
public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Sequences
import PaperLib.Topology.Cardinal.ClosedFilter
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sequential and Tightness Properties of Dual Unit Balls in Banach Spaces

This module formalizes the foundational definitions, dual-ball topological bridges, and
unconditional diagram implications from Section 1 of Gonzalo Martínez-Cervantes and
Alejandro Poveda, *"On the property (C) of Corson and other sequential properties of Banach
spaces"* (`arXiv:2303.02122v1`).

## Main definitions

All declarations reside in `namespace Papers.arxiv_2303_02122`:

- `dualUnitBall X`: the closed unit ball `B_{X*}` of the continuous dual viewed as a subset of
  `WeakDual ℝ X` equipped with the weak-star topology.
- `HasWeakStarAngelicDual X`: `(B_{X*}, w*)` is a Fréchet–Urysohn space.
- `HasWeakStarSequentialDualBall X`: `(B_{X*}, w*)` is a sequential space.
- `HasWeakStarSeqCompactDualBall X`: `(B_{X*}, w*)` is sequentially compact.
- `HasCountablyTightDualBall X`: `(B_{X*}, w*)` has countable tightness.
- `HasPropertyE X`: property `ℰ` of Plichko–Yost — every point in the weak-star closure of a
  convex subset `C ⊆ B_{X*}` is the weak-star limit of a sequence in `C`.
- `HasPropertyEPrime X`: property `ℰ'` — every weak-star sequentially closed convex subset of
  `B_{X*}` is weak-star closed.
- `IsConvexBlockSubsequence x y`: `y` is a convex block subsequence of `x` formed over finite
  index blocks `I_k ⊆ ℕ` satisfying `max I_k < min I_{k+1}` and convex weights `a_n ∈ [0, 1]`
  with `∑_{n ∈ I_k} a_n = 1`.
- `HasWeakStarConvexBlockCompactDualBall X`: every norm-bounded sequence in `StrongDual ℝ X`
  admits a convex block subsequence converging in the weak-star topology.

## Main results

- Subtype/ambient weak-star bridges (`isClosed_subtype_dualUnitBall_iff`,
  `isSeqClosed_subtype_dualUnitBall_iff`, `closure_image_val_dualUnitBall`) and sequential
  closure properties (`normClosure_subset_seqClosure_toWeakDual`,
  `seqClosure_subset_dualUnitBall`, `convex_seqClosure`).
- `hasCorsonProperty_iff_dualUnitBall_countable_closure`: R. Pol's characterization of Corson's
  property `(C)` on `dualUnitBall X`.
- Compact-space sequential implications (`compact_sequentialSpace_of_frechetUrysohnSpace`,
  `compact_seqCompactSpace_of_sequentialSpace`, `compact_isCountablyTight_of_sequentialSpace`)
  and Banach-space unconditional implications (`hasPropertyE_of_hasWeakStarAngelicDual`,
  `hasPropertyEPrime_of_hasPropertyE`, `hasPropertyEPrime_of_hasWeakStarSequentialDualBall`,
  `hasWeakStarConvexBlockCompactDualBall_of_hasWeakStarSeqCompactDualBall`,
  `hasCorsonProperty_of_hasCountablyTightDualBall`,
  `hasCorsonProperty_of_lindelofSpace_weakSpace`).
- `hasWeakStarAngelicDual_of_separableSpace` and `infinite_dimensional_lp_two_witness`: joint
  non-vacuity on the infinite-dimensional separable Hilbert space `ℓ²(ℕ)`, together with negative
  sharpness witnesses on `ℓ^∞(ℝ)`.

## Source correspondence

- `arXiv:2303.02122v1`, Section 1 (`main.tex:231–238, 247–325`): definitions of property `(C)`,
  Pol's theorem (`main.tex:249–251`), weak-star angelic/sequential/sequentially compact/countably
  tight dual balls (`main.tex:254–268`), compact-space Diagram 1 (`main.tex:273–298`),
  properties `ℰ` and `ℰ'` (`main.tex:302–305`), convex block subsequences and weak-star convex
  block compact dual ball (unnumbered Definition, `main.tex:310–318`), Banach-space
  Diagram 2 (`main.tex:328–379`), weak-Lindelöf implication (`main.tex:406`), and weak-star
  sequential closure `S(C)` (`main.tex:447–449`).

All proofs in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02122

open Filter Set
open scoped Topology

/-! ### Dual unit ball and weak-star / sequential-closure API -/

/-- The closed unit ball `B_{X*}` of the continuous dual of a real seminormed space `X`, viewed
as a subset of `WeakDual ℝ X` endowed with the weak-star topology. -/
noncomputable def dualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (WeakDual ℝ X) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1

/-- Unapplied definitional equation for `dualUnitBall`. -/
theorem dualUnitBall_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    dualUnitBall X = WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1 := by
  rfl

/-- A weak-star functional belongs to `dualUnitBall X` if and only if its operator norm is at
most `1`. -/
@[simp, grind =]
theorem mem_dualUnitBall_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x : WeakDual ℝ X} :
    x ∈ dualUnitBall X ↔ ‖WeakDual.toStrongDual x‖ ≤ 1 := by
  simp [dualUnitBall]

/-- The image of a strong dual functional under `StrongDual.toWeakDual` belongs to
`dualUnitBall X` if and only if its operator norm is at most `1`. -/
theorem strongDual_toWeakDual_mem_dualUnitBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {f : StrongDual ℝ X} :
    StrongDual.toWeakDual f ∈ dualUnitBall X ↔ ‖f‖ ≤ 1 := by
  simp

/-- The zero functional belongs to `dualUnitBall X`. -/
theorem zero_mem_dualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    (0 : WeakDual ℝ X) ∈ dualUnitBall X := by
  simp

/-- The dual unit ball `dualUnitBall X` is closed in the weak-star topology. -/
theorem isClosed_dualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    IsClosed (dualUnitBall X) :=
  WeakDual.isClosed_closedBall (0 : StrongDual ℝ X) 1

/-- By the Banach–Alaoglu theorem, `dualUnitBall X` is compact in the weak-star topology. -/
theorem isCompact_dualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    IsCompact (dualUnitBall X) :=
  WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1

/-- The dual unit ball `dualUnitBall X` is convex over `ℝ`. -/
theorem convex_dualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Convex ℝ (dualUnitBall X) :=
  (convex_closedBall (0 : StrongDual ℝ X) 1).linear_preimage WeakDual.toStrongDual.toLinearMap

/-- Compactness of the weak-star dual unit ball subtype `↥(dualUnitBall X)`. -/
instance instCompactSpaceDualUnitBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    CompactSpace ↥(dualUnitBall X) :=
  isCompact_iff_compactSpace.mp (isCompact_dualUnitBall X)

/-- Because `dualUnitBall X` is weak-star closed, a subset of `↥(dualUnitBall X)` is closed in
the subspace topology if and only if its ambient image in `WeakDual ℝ X` is weak-star closed. -/
theorem isClosed_subtype_dualUnitBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set ↥(dualUnitBall X)} :
    IsClosed S ↔ IsClosed ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S) :=
  (isClosed_dualUnitBall X).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed

/-- Because `dualUnitBall X` is weak-star closed, a subset of `↥(dualUnitBall X)` is
sequentially closed in the subspace topology if and only if its ambient image in `WeakDual ℝ X`
is weak-star sequentially closed. -/
theorem isSeqClosed_subtype_dualUnitBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set ↥(dualUnitBall X)} :
    IsSeqClosed S ↔ IsSeqClosed ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S) := by
  constructor
  · intro hS u z hu hlim
    have huB : ∀ n, u n ∈ dualUnitBall X := fun n ↦
      Subtype.coe_image_subset (dualUnitBall X) S (hu n)
    have hxB := (isClosed_dualUnitBall X).mem_of_tendsto hlim (Eventually.of_forall huB)
    let v : ℕ → ↥(dualUnitBall X) := fun n ↦ ⟨u n, huB n⟩
    have hvS : ∀ n, v n ∈ S := by
      intro n
      rcases hu n with ⟨w, hwS, hwval⟩
      have hvw : v n = w := Subtype.ext hwval.symm
      exact hvw ▸ hwS
    have hvlim : Tendsto v atTop (𝓝 ⟨z, hxB⟩) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim
    exact ⟨⟨z, hxB⟩, hS hvS hvlim, rfl⟩
  · intro hS
    have hpre : IsSeqClosed ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) ⁻¹'
        ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S)) :=
      hS.preimage continuous_subtype_val.seqContinuous
    rwa [Subtype.coe_injective.preimage_image] at hpre

/-- Ambient weak-star closure commutes with coercion from the closed subspace
`↥(dualUnitBall X)`. -/
theorem closure_image_val_dualUnitBall {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set ↥(dualUnitBall X)) :
    closure ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S) =
      (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' closure S :=
  (isClosed_dualUnitBall X).isClosedEmbedding_subtypeVal.closure_image_eq S

/-- For any subset `C` of `StrongDual ℝ X`, the image under `StrongDual.toWeakDual` of its
operator-norm closure is contained in the weak-star sequential closure of its image. -/
theorem normClosure_subset_seqClosure_toWeakDual {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set (StrongDual ℝ X)} :
    StrongDual.toWeakDual '' closure C ⊆ seqClosure (StrongDual.toWeakDual '' C) := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, huC, huf⟩ := mem_closure_iff_seq_limit.mp hf
  exact ⟨fun n ↦ StrongDual.toWeakDual (u n), fun n ↦ mem_image_of_mem _ (huC n),
    (NormedSpace.Dual.toWeakDual_continuous.tendsto f).comp huf⟩

/-- The weak-star sequential closure of any subset of `dualUnitBall X` remains inside
`dualUnitBall X`. -/
theorem seqClosure_subset_dualUnitBall {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set (WeakDual ℝ X)} (hC : C ⊆ dualUnitBall X) :
    seqClosure C ⊆ dualUnitBall X :=
  seqClosure_subset_closure.trans (closure_minimal hC (isClosed_dualUnitBall X))

/-- The weak-star sequential closure of a convex subset of `WeakDual ℝ X` is convex. -/
theorem convex_seqClosure {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set (WeakDual ℝ X)} (hC : Convex ℝ C) :
    Convex ℝ (seqClosure C) := by
  rintro x ⟨u, huC, hux⟩ y ⟨v, hvC, hvy⟩ a b ha hb hab
  exact ⟨fun n ↦ a • u n + b • v n, fun n ↦ hC (huC n) (hvC n) ha hb hab,
    (hux.const_smul a).add (hvy.const_smul b)⟩

/-! ### Sequential and tightness properties of dual unit balls -/

/-- A real seminormed space `X` has *weak-star angelic dual* if its closed dual unit ball
`↥(dualUnitBall X)` is a Fréchet–Urysohn space in the weak-star topology. -/
def HasWeakStarAngelicDual (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  FrechetUrysohnSpace ↥(dualUnitBall X)

/-- Unapplied definitional equation for `HasWeakStarAngelicDual`. -/
theorem hasWeakStarAngelicDual_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasWeakStarAngelicDual X = FrechetUrysohnSpace ↥(dualUnitBall X) := by
  rfl

/-- Logical equivalence unfolding `HasWeakStarAngelicDual`. -/
@[simp, grind =]
theorem hasWeakStarAngelicDual_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasWeakStarAngelicDual X ↔ FrechetUrysohnSpace ↥(dualUnitBall X) := by
  rfl

/-- A real seminormed space `X` has *weak-star sequential dual ball* if `↥(dualUnitBall X)` is a
sequential space in the weak-star topology. -/
def HasWeakStarSequentialDualBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  SequentialSpace ↥(dualUnitBall X)

/-- Unapplied definitional equation for `HasWeakStarSequentialDualBall`. -/
theorem hasWeakStarSequentialDualBall_def (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarSequentialDualBall X = SequentialSpace ↥(dualUnitBall X) := by
  rfl

/-- Logical equivalence unfolding `HasWeakStarSequentialDualBall`. -/
@[simp, grind =]
theorem hasWeakStarSequentialDualBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarSequentialDualBall X ↔ SequentialSpace ↥(dualUnitBall X) := by
  rfl

/-- A real seminormed space `X` has *weak-star sequentially compact dual ball* if
`↥(dualUnitBall X)` is sequentially compact in the weak-star topology. -/
def HasWeakStarSeqCompactDualBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  SeqCompactSpace ↥(dualUnitBall X)

/-- Unapplied definitional equation for `HasWeakStarSeqCompactDualBall`. -/
theorem hasWeakStarSeqCompactDualBall_def (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarSeqCompactDualBall X = SeqCompactSpace ↥(dualUnitBall X) := by
  rfl

/-- Logical equivalence unfolding `HasWeakStarSeqCompactDualBall`. -/
@[simp, grind =]
theorem hasWeakStarSeqCompactDualBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarSeqCompactDualBall X ↔ SeqCompactSpace ↥(dualUnitBall X) := by
  rfl

/-- A real seminormed space `X` has *countably tight dual ball* if `↥(dualUnitBall X)` has
countable tightness in the weak-star topology. -/
def HasCountablyTightDualBall (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  TopologicalSpace.IsCountablyTight ↥(dualUnitBall X)

/-- Unapplied definitional equation for `HasCountablyTightDualBall`. -/
theorem hasCountablyTightDualBall_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasCountablyTightDualBall X = TopologicalSpace.IsCountablyTight ↥(dualUnitBall X) := by
  rfl

/-- Logical equivalence unfolding `HasCountablyTightDualBall`. -/
@[simp, grind =]
theorem hasCountablyTightDualBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasCountablyTightDualBall X ↔ TopologicalSpace.IsCountablyTight ↥(dualUnitBall X) := by
  rfl

/-- A real seminormed space `X` has *property `ℰ`* if for every convex subset `C` of
`dualUnitBall X`, every point in the weak-star closure of `C` is the weak-star limit of a
sequence in `C`. -/
def HasPropertyE (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C →
    ∀ x ∈ closure C, ∃ u : ℕ → WeakDual ℝ X, (∀ n, u n ∈ C) ∧ Tendsto u atTop (𝓝 x)

/-- Unapplied definitional equation for `HasPropertyE`. -/
theorem hasPropertyE_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasPropertyE X = ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C →
      ∀ x ∈ closure C, ∃ u : ℕ → WeakDual ℝ X, (∀ n, u n ∈ C) ∧ Tendsto u atTop (𝓝 x) := by
  rfl

/-- Logical equivalence unfolding `HasPropertyE`. -/
@[simp, grind =]
theorem hasPropertyE_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasPropertyE X ↔ ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C →
      ∀ x ∈ closure C, ∃ u : ℕ → WeakDual ℝ X, (∀ n, u n ∈ C) ∧ Tendsto u atTop (𝓝 x) := by
  rfl

/-- A space `X` has property `ℰ` if and only if for every convex subset `C ⊆ dualUnitBall X`,
its weak-star sequential closure `seqClosure C` coincides with its weak-star closure
`closure C`. -/
theorem hasPropertyE_iff_seqClosure_eq_closure (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasPropertyE X ↔
      ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C → seqClosure C = closure C := by
  rw [hasPropertyE_iff]
  refine ⟨fun h C hCB hC ↦ Subset.antisymm seqClosure_subset_closure (h C hCB hC),
    fun h C hCB hC x hx ↦ ?_⟩
  rw [← h C hCB hC] at hx
  exact hx

/-- A real seminormed space `X` has *property `ℰ'`* if every weak-star sequentially closed
convex subset of `dualUnitBall X` is weak-star closed. -/
def HasPropertyEPrime (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C → IsSeqClosed C → IsClosed C

/-- Unapplied definitional equation for `HasPropertyEPrime`. -/
theorem hasPropertyEPrime_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasPropertyEPrime X =
      ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C → IsSeqClosed C → IsClosed C := by
  rfl

/-- Logical equivalence unfolding `HasPropertyEPrime`. -/
@[simp, grind =]
theorem hasPropertyEPrime_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasPropertyEPrime X ↔
      ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C → IsSeqClosed C → IsClosed C := by
  rfl

/-- Characterization of `HasPropertyEPrime X` inside the subspace `↥(dualUnitBall X)`: every
sequentially closed subset of `↥(dualUnitBall X)` whose ambient image in `WeakDual ℝ X` is
convex is closed in `↥(dualUnitBall X)`. -/
theorem hasPropertyEPrime_iff_subtype (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasPropertyEPrime X ↔
      ∀ S : Set ↥(dualUnitBall X),
        Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S) →
          IsSeqClosed S → IsClosed S := by
  rw [hasPropertyEPrime_iff]
  constructor
  · intro h S hconv hseq
    rw [isClosed_subtype_dualUnitBall_iff]
    exact h _ (Subtype.coe_image_subset (dualUnitBall X) S) hconv
      (isSeqClosed_subtype_dualUnitBall_iff.mp hseq)
  · intro h C hCB hconv hseq
    let S : Set ↥(dualUnitBall X) := (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) ⁻¹' C
    have himg : (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S = C :=
      Subtype.coe_image_of_subset hCB
    rw [← himg, ← isClosed_subtype_dualUnitBall_iff]
    apply h S
    · rwa [himg]
    · rw [isSeqClosed_subtype_dualUnitBall_iff, himg]
      exact hseq

/-! ### Convex block subsequences and weak-star convex block compactness -/

/-- A sequence `y : ℕ → E` in a real module `E` is a *convex block subsequence* of `x : ℕ → E`
if there exist nonempty finite subsets `I k ⊆ ℕ` with `max (I k) < min (I (k + 1))` and scalar
weights `a : ℕ → ℝ` in `[0, 1]` with `∑ n ∈ I k, a n = 1` such that
`y k = ∑ n ∈ I k, a n • x n` for every `k : ℕ`. -/
def IsConvexBlockSubsequence {E : Type*} [AddCommMonoid E] [Module ℝ E] (x y : ℕ → E) : Prop :=
  ∃ (I : ℕ → Finset ℕ) (hI : ∀ k, (I k).Nonempty) (a : ℕ → ℝ),
    (∀ k, (I k).max' (hI k) < (I (k + 1)).min' (hI (k + 1))) ∧
      (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, ∑ n ∈ I k, a n = 1) ∧
      ∀ k, y k = ∑ n ∈ I k, a n • x n

/-- Unapplied definitional equation for `IsConvexBlockSubsequence`. -/
theorem isConvexBlockSubsequence_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (x y : ℕ → E) :
    IsConvexBlockSubsequence x y =
      ∃ (I : ℕ → Finset ℕ) (hI : ∀ k, (I k).Nonempty) (a : ℕ → ℝ),
        (∀ k, (I k).max' (hI k) < (I (k + 1)).min' (hI (k + 1))) ∧
          (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ k, ∑ n ∈ I k, a n = 1) ∧
          ∀ k, y k = ∑ n ∈ I k, a n • x n := by
  rfl

/-- Logical equivalence unfolding `IsConvexBlockSubsequence`. -/
@[simp, grind =]
theorem isConvexBlockSubsequence_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {x y : ℕ → E} :
    IsConvexBlockSubsequence x y ↔
      ∃ (I : ℕ → Finset ℕ) (hI : ∀ k, (I k).Nonempty) (a : ℕ → ℝ),
        (∀ k, (I k).max' (hI k) < (I (k + 1)).min' (hI (k + 1))) ∧
          (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ k, ∑ n ∈ I k, a n = 1) ∧
          ∀ k, y k = ∑ n ∈ I k, a n • x n := by
  rfl

/-- Every subsequence `x ∘ φ` along a strictly increasing index map `φ : ℕ → ℕ` is a convex
block subsequence of `x`. -/
theorem isConvexBlockSubsequence_of_strictMono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsConvexBlockSubsequence x (x ∘ φ) := by
  refine ⟨fun k ↦ {φ k}, fun k ↦ Finset.singleton_nonempty (φ k), fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
  · intro k
    simpa using hφ (Nat.lt_succ_self k)
  · exact fun _ ↦ ⟨zero_le_one, le_rfl⟩
  · exact fun _ ↦ by simp
  · exact fun _ ↦ by simp

/-- Convex combinations over a finite index set remain in a convex set of an `AddCommMonoid`
module over `ℝ`. -/
private theorem convex_sum_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {t : Finset ℕ} {w : ℕ → ℝ} {z : ℕ → E}
    (hw0 : ∀ n ∈ t, 0 ≤ w n) (hw1 : ∑ n ∈ t, w n = 1) (hz : ∀ n ∈ t, z n ∈ s) :
    ∑ n ∈ t, w n • z n ∈ s := by
  induction t using Finset.cons_induction generalizing w with
  | empty => simp at hw1
  | cons m u hmu ih =>
    rw [Finset.sum_cons] at hw1 ⊢
    have hwm0 : 0 ≤ w m := hw0 m (Finset.mem_cons_self m u)
    have hzm : z m ∈ s := hz m (Finset.mem_cons_self m u)
    have hwu0 : ∀ n ∈ u, 0 ≤ w n := fun n hn ↦ hw0 n (Finset.mem_cons.mpr (Or.inr hn))
    have hzu : ∀ n ∈ u, z n ∈ s := fun n hn ↦ hz n (Finset.mem_cons.mpr (Or.inr hn))
    have hS0 : 0 ≤ ∑ n ∈ u, w n := Finset.sum_nonneg hwu0
    rcases eq_or_lt_of_le hS0 with hSeq | hSpos
    · have hwm1 : w m = 1 := by linarith
      have hwu_zero : ∀ n ∈ u, w n = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hwu0).mp hSeq.symm
      have hsum_zero : ∑ n ∈ u, w n • z n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [hwu_zero n hn]
      simpa [hwm1, hsum_zero] using hzm
    · let S : ℝ := ∑ n ∈ u, w n
      have hS_ne : S ≠ 0 := hSpos.ne'
      have hy' : ∑ n ∈ u, (S⁻¹ * w n) • z n ∈ s := by
        refine ih (fun n hn ↦ mul_nonneg (inv_nonneg.mpr hSpos.le) (hwu0 n hn)) ?_ hzu
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hS_ne
      have hscale : S • ∑ n ∈ u, (S⁻¹ * w n) • z n = ∑ n ∈ u, w n • z n := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hS_ne, one_mul]
      rw [← hscale]
      exact hs hzm hy' hwm0 hSpos.le hw1

/-- Every term of a convex block subsequence of `x` belongs to `convexHull ℝ (Set.range x)`. -/
theorem IsConvexBlockSubsequence.mem_convexHull_range {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {x y : ℕ → E} (hy : IsConvexBlockSubsequence x y) (k : ℕ) :
    y k ∈ convexHull ℝ (Set.range x) := by
  rcases hy with ⟨I, _, a, _, ha01, hasum, hyk⟩
  rw [hyk k]
  exact convex_sum_mem (convex_convexHull ℝ (Set.range x)) (fun n _ ↦ (ha01 n).1) (hasum k)
    fun n _ ↦ subset_convexHull ℝ (Set.range x) ⟨n, rfl⟩

/-- Scaling both `x` and `y` by a real constant `c` preserves `IsConvexBlockSubsequence`. -/
theorem IsConvexBlockSubsequence.smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {x y : ℕ → E} (hy : IsConvexBlockSubsequence x y) (c : ℝ) :
    IsConvexBlockSubsequence (fun n ↦ c • x n) (fun k ↦ c • y k) := by
  rcases hy with ⟨I, hI, a, hord, ha01, hasum, hyk⟩
  refine ⟨I, hI, a, hord, ha01, hasum, fun k ↦ ?_⟩
  dsimp only
  rw [hyk k, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ smul_comm c (a n) (x n)

/-- Strictly ordered finite blocks satisfy `max (I j) < min (I k)` whenever `j < k`. -/
private theorem max'_lt_min'_of_lt {I : ℕ → Finset ℕ} (hI : ∀ k, (I k).Nonempty)
    (hord : ∀ k, (I k).max' (hI k) < (I (k + 1)).min' (hI (k + 1))) {j k : ℕ} (hjk : j < k) :
    (I j).max' (hI j) < (I k).min' (hI k) := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · exact ((ih hlt).trans_le ((I m).min'_le _ ((I m).max'_mem (hI m)))).trans (hord m)
    · exact hord j

/-- If convex weights `b k n` are specified block-by-block on strictly ordered finite blocks
`I k`, they splice into a single sequence `a : ℕ → ℝ` witnessing `IsConvexBlockSubsequence` by
pairwise disjointness of the blocks `I k`. -/
theorem isConvexBlockSubsequence_of_blockWeights {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {x y : ℕ → E} (I : ℕ → Finset ℕ) (hI : ∀ k, (I k).Nonempty)
    (hord : ∀ k, (I k).max' (hI k) < (I (k + 1)).min' (hI (k + 1)))
    (b : ℕ → ℕ → ℝ) (hb01 : ∀ k, ∀ n ∈ I k, b k n ∈ Set.Icc (0 : ℝ) 1)
    (hbsum : ∀ k, ∑ n ∈ I k, b k n = 1) (hy : ∀ k, y k = ∑ n ∈ I k, b k n • x n) :
    IsConvexBlockSubsequence x y := by
  classical
  have huniq : ∀ {j k n : ℕ}, n ∈ I j → n ∈ I k → j = k := by
    intro j k n hnj hnk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact absurd (((I j).le_max' n hnj).trans_lt
        ((max'_lt_min'_of_lt hI hord hlt).trans_le ((I k).min'_le n hnk))) (lt_irrefl n)
    · rfl
    · exact absurd (((I k).le_max' n hnk).trans_lt
        ((max'_lt_min'_of_lt hI hord hgt).trans_le ((I j).min'_le n hnj))) (lt_irrefl n)
  let a : ℕ → ℝ := fun n ↦ if h : ∃ k, n ∈ I k then b (Classical.choose h) n else 0
  have ha_eq : ∀ k, ∀ n ∈ I k, a n = b k n := by
    intro k n hnk
    dsimp only [a]
    split_ifs with hex
    · rw [huniq (Classical.choose_spec hex) hnk]
    · exact absurd ⟨k, hnk⟩ hex
  refine ⟨I, hI, a, hord, ?_, ?_, ?_⟩
  · intro n
    dsimp only [a]
    split_ifs with hex
    · exact hb01 (Classical.choose hex) n (Classical.choose_spec hex)
    · exact ⟨le_rfl, zero_le_one⟩
  · intro k
    rw [Finset.sum_congr rfl (ha_eq k)]
    exact hbsum k
  · intro k
    rw [hy k]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [ha_eq k n hn]

/-- A real seminormed space `X` has *weak-star convex block compact dual ball* if every
norm-bounded sequence in `StrongDual ℝ X` admits a convex block subsequence converging in
`WeakDual ℝ X` with respect to the weak-star topology. -/
def HasWeakStarConvexBlockCompactDualBall (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ x : ℕ → StrongDual ℝ X, Bornology.IsBounded (Set.range x) →
    ∃ (y : ℕ → StrongDual ℝ X) (z : WeakDual ℝ X),
      IsConvexBlockSubsequence x y ∧
        Tendsto (fun k ↦ StrongDual.toWeakDual (y k)) atTop (𝓝 z)

/-- Unapplied definitional equation for `HasWeakStarConvexBlockCompactDualBall`. -/
theorem hasWeakStarConvexBlockCompactDualBall_def (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarConvexBlockCompactDualBall X =
      ∀ x : ℕ → StrongDual ℝ X, Bornology.IsBounded (Set.range x) →
        ∃ (y : ℕ → StrongDual ℝ X) (z : WeakDual ℝ X),
          IsConvexBlockSubsequence x y ∧
            Tendsto (fun k ↦ StrongDual.toWeakDual (y k)) atTop (𝓝 z) := by
  rfl

/-- Logical equivalence unfolding `HasWeakStarConvexBlockCompactDualBall`. -/
@[simp, grind =]
theorem hasWeakStarConvexBlockCompactDualBall_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasWeakStarConvexBlockCompactDualBall X ↔
      ∀ x : ℕ → StrongDual ℝ X, Bornology.IsBounded (Set.range x) →
        ∃ (y : ℕ → StrongDual ℝ X) (z : WeakDual ℝ X),
          IsConvexBlockSubsequence x y ∧
            Tendsto (fun k ↦ StrongDual.toWeakDual (y k)) atTop (𝓝 z) := by
  rfl

/-- By homogeneity, `HasWeakStarConvexBlockCompactDualBall X` is equivalent to every sequence
in the closed unit ball of `StrongDual ℝ X` admitting a weak-star convergent convex block
subsequence. -/
theorem hasWeakStarConvexBlockCompactDualBall_iff_norm_le_one (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasWeakStarConvexBlockCompactDualBall X ↔
      ∀ x : ℕ → StrongDual ℝ X, (∀ n, ‖x n‖ ≤ 1) →
        ∃ (y : ℕ → StrongDual ℝ X) (z : WeakDual ℝ X),
          IsConvexBlockSubsequence x y ∧
            Tendsto (fun k ↦ StrongDual.toWeakDual (y k)) atTop (𝓝 z) := by
  rw [hasWeakStarConvexBlockCompactDualBall_iff]
  constructor
  · intro h x hx
    refine h x ((Metric.isBounded_closedBall (x := (0 : StrongDual ℝ X)) (r := 1)).subset ?_)
    rintro _ ⟨n, rfl⟩
    simpa using hx n
  · intro h x hxb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hxb
    let M : ℝ := max C 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hnorm : ∀ n, ‖M⁻¹ • x n‖ ≤ 1 := by
      intro n
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
      have hxn : ‖x n‖ ≤ M := (hC (x n) ⟨n, rfl⟩).trans (le_max_left C 1)
      calc
        M⁻¹ * ‖x n‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hxn (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    obtain ⟨y', z', hy', hz'⟩ := h (fun n ↦ M⁻¹ • x n) hnorm
    refine ⟨fun k ↦ M • y' k, M • z', ?_, ?_⟩
    · have hsmul := hy'.smul M
      simpa [smul_smul, mul_inv_cancel₀ hM_pos.ne'] using hsmul
    · simpa [map_smul] using hz'.const_smul M

/-! ### Pol's characterization and unconditional diagram implications -/

/-- **Pol's Characterization Theorem** restated on `dualUnitBall X`: a complete real
seminormed space `X` has Corson's property `(C)` if and only if every point in the weak-star
closure of any convex subset `C ⊆ dualUnitBall X` lies in the weak-star closure of a countable
subset of `C`. -/
theorem hasCorsonProperty_iff_dualUnitBall_countable_closure (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    NormedSpace.HasCorsonProperty X ↔
      ∀ C : Set (WeakDual ℝ X), C ⊆ dualUnitBall X → Convex ℝ C →
        ∀ f₀ ∈ closure C, ∃ D ⊆ C, D.Countable ∧ f₀ ∈ closure D := by
  simpa only [dualUnitBall_def] using
    NormedSpace.hasCorsonProperty_iff_dualClosedBall_countable_closure X

/-- Every Fréchet–Urysohn topological space (and in particular every Fréchet–Urysohn compact
space) is sequential. -/
theorem compact_sequentialSpace_of_frechetUrysohnSpace (K : Type*) [TopologicalSpace K]
    [FrechetUrysohnSpace K] :
    SequentialSpace K :=
  inferInstance

/-- Every sequential compact topological space is sequentially compact. -/
theorem compact_seqCompactSpace_of_sequentialSpace (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [SequentialSpace K] :
    SeqCompactSpace K :=
  inferInstance

/-- Every sequential topological space (and in particular every sequential compact space) has
countable tightness. -/
theorem compact_isCountablyTight_of_sequentialSpace (K : Type*) [TopologicalSpace K]
    [SequentialSpace K] :
    TopologicalSpace.IsCountablyTight K :=
  TopologicalSpace.isCountablyTight_of_sequentialSpace K

/-- Every Fréchet–Urysohn compact topological space is sequentially compact and has countable
tightness. -/
theorem compact_seqCompactSpace_and_isCountablyTight_of_frechetUrysohnSpace (K : Type*)
    [TopologicalSpace K] [CompactSpace K] [FrechetUrysohnSpace K] :
    SeqCompactSpace K ∧ TopologicalSpace.IsCountablyTight K :=
  let _ : SequentialSpace K := compact_sequentialSpace_of_frechetUrysohnSpace K
  ⟨compact_seqCompactSpace_of_sequentialSpace K, compact_isCountablyTight_of_sequentialSpace K⟩

/-- Every space with weak-star angelic dual has weak-star sequential dual ball. -/
theorem hasWeakStarSequentialDualBall_of_hasWeakStarAngelicDual {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (h : HasWeakStarAngelicDual X) :
    HasWeakStarSequentialDualBall X := by
  rw [hasWeakStarAngelicDual_iff] at h
  exact compact_sequentialSpace_of_frechetUrysohnSpace ↥(dualUnitBall X)

/-- Every space with weak-star sequential dual ball has weak-star sequentially compact dual
ball. -/
theorem hasWeakStarSeqCompactDualBall_of_hasWeakStarSequentialDualBall {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (h : HasWeakStarSequentialDualBall X) :
    HasWeakStarSeqCompactDualBall X := by
  rw [hasWeakStarSequentialDualBall_iff] at h
  exact compact_seqCompactSpace_of_sequentialSpace ↥(dualUnitBall X)

/-- Every space with weak-star sequential dual ball has weak-star countably tight dual ball. -/
theorem hasCountablyTightDualBall_of_hasWeakStarSequentialDualBall {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (h : HasWeakStarSequentialDualBall X) :
    HasCountablyTightDualBall X := by
  rw [hasWeakStarSequentialDualBall_iff] at h
  exact compact_isCountablyTight_of_sequentialSpace ↥(dualUnitBall X)

/-- Every complete real seminormed space with weak-star countably tight dual ball has Corson's
property `(C)`. -/
theorem hasCorsonProperty_of_hasCountablyTightDualBall {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (h : HasCountablyTightDualBall X) :
    NormedSpace.HasCorsonProperty X :=
  NormedSpace.hasCorsonProperty_of_isCountablyTight_dualClosedBall X h

/-- Every space with weak-star angelic dual satisfies property `ℰ`. -/
theorem hasPropertyE_of_hasWeakStarAngelicDual {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (h : HasWeakStarAngelicDual X) :
    HasPropertyE X := by
  rw [hasWeakStarAngelicDual_iff] at h
  intro C hCB _ x hx
  have hxB : x ∈ dualUnitBall X := closure_minimal hCB (isClosed_dualUnitBall X) hx
  let S : Set ↥(dualUnitBall X) := (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) ⁻¹' C
  have himg : (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' S = C :=
    Subtype.coe_image_of_subset hCB
  have hx_sub : (⟨x, hxB⟩ : ↥(dualUnitBall X)) ∈ closure S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
    exact hx
  obtain ⟨u, huS, hulim⟩ := mem_closure_iff_seq_limit.mp hx_sub
  refine ⟨fun n ↦ (u n : WeakDual ℝ X), fun n ↦ ?_,
    (continuous_subtype_val.tendsto ⟨x, hxB⟩).comp hulim⟩
  rw [← himg]
  exact mem_image_of_mem Subtype.val (huS n)

/-- Property `ℰ` implies property `ℰ'`. -/
theorem hasPropertyEPrime_of_hasPropertyE {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (h : HasPropertyE X) :
    HasPropertyEPrime X := by
  intro C hCB hconv hseq
  have hcl : seqClosure C = closure C :=
    (hasPropertyE_iff_seqClosure_eq_closure X).mp h C hCB hconv
  rw [hseq.seqClosure_eq] at hcl
  exact isClosed_of_closure_subset hcl.symm.subset

/-- Every space with weak-star sequential dual ball satisfies property `ℰ'`. -/
theorem hasPropertyEPrime_of_hasWeakStarSequentialDualBall {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (h : HasWeakStarSequentialDualBall X) :
    HasPropertyEPrime X := by
  rw [hasWeakStarSequentialDualBall_iff] at h
  rw [hasPropertyEPrime_iff_subtype]
  intro S _ hseq
  exact isSeqClosed_iff_isClosed.mp hseq

/-- Every space with weak-star sequentially compact dual ball has weak-star convex block
compact dual ball. -/
theorem hasWeakStarConvexBlockCompactDualBall_of_hasWeakStarSeqCompactDualBall {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (h : HasWeakStarSeqCompactDualBall X) :
    HasWeakStarConvexBlockCompactDualBall X := by
  rw [hasWeakStarSeqCompactDualBall_iff] at h
  rw [hasWeakStarConvexBlockCompactDualBall_iff_norm_le_one]
  intro x hx
  let u : ℕ → ↥(dualUnitBall X) := fun n ↦
    ⟨StrongDual.toWeakDual (x n), strongDual_toWeakDual_mem_dualUnitBall_iff.mpr (hx n)⟩
  obtain ⟨z, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  exact ⟨x ∘ φ, (z : WeakDual ℝ X), isConvexBlockSubsequence_of_strictMono x hφ,
    (continuous_subtype_val.tendsto z).comp hlim⟩

/-- Every real seminormed space whose weak topology `WeakSpace ℝ X` is Lindelöf has Corson's
property `(C)`. -/
theorem hasCorsonProperty_of_lindelofSpace_weakSpace (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [LindelofSpace (WeakSpace ℝ X)] :
    NormedSpace.HasCorsonProperty X :=
  NormedSpace.hasCorsonProperty_of_lindelofSpace_weakSpace X

/-! ### Separable Banach spaces and infinite-dimensional witnesses -/

/-- Every separable real seminormed space has weak-star metrizable, hence Fréchet–Urysohn,
closed dual unit ball (`HasWeakStarAngelicDual X`). -/
theorem hasWeakStarAngelicDual_of_separableSpace (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] :
    HasWeakStarAngelicDual X := by
  rw [hasWeakStarAngelicDual_iff]
  have : TopologicalSpace.MetrizableSpace ↥(dualUnitBall X) :=
    WeakDual.metrizable_of_isCompact ℝ X (dualUnitBall X) (isCompact_dualUnitBall X)
  infer_instance

/-- Joint non-vacuity witness on the infinite-dimensional separable Hilbert space `ℓ²(ℕ)`:
`lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ` and simultaneously satisfies all eight
dual-ball sequential, convex-block, tightness, and Corson properties in Diagram 2. -/
theorem infinite_dimensional_lp_two_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasWeakStarAngelicDual (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasWeakStarSequentialDualBall (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasWeakStarSeqCompactDualBall (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasCountablyTightDualBall (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasPropertyE (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasPropertyEPrime (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasWeakStarConvexBlockCompactDualBall (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      NormedSpace.HasCorsonProperty (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hnot_fin : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    intro hfin
    have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single 2 i (1 : ℝ)) :=
      lp.linearIndependent_single_one
    have : Finite ℕ := hli.finite
    exact not_finite ℕ
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hang : HasWeakStarAngelicDual (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasWeakStarAngelicDual_of_separableSpace (lp (fun _ : ℕ ↦ ℝ) 2)
  have hseq : HasWeakStarSequentialDualBall (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasWeakStarSequentialDualBall_of_hasWeakStarAngelicDual hang
  have hsc : HasWeakStarSeqCompactDualBall (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasWeakStarSeqCompactDualBall_of_hasWeakStarSequentialDualBall hseq
  have hct : HasCountablyTightDualBall (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasCountablyTightDualBall_of_hasWeakStarSequentialDualBall hseq
  have hE : HasPropertyE (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasPropertyE_of_hasWeakStarAngelicDual hang
  have hEp : HasPropertyEPrime (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasPropertyEPrime_of_hasPropertyE hE
  have hcbc : HasWeakStarConvexBlockCompactDualBall (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasWeakStarConvexBlockCompactDualBall_of_hasWeakStarSeqCompactDualBall hsc
  have hC : NormedSpace.HasCorsonProperty (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hasCorsonProperty_of_hasCountablyTightDualBall hct
  exact ⟨hnot_fin, hang, hseq, hsc, hct, hE, hEp, hcbc, hC⟩

/-- Negative sharpness witness: the dual unit ball of `ℓ^∞(ℝ)` (`lp (fun _ : ℝ ↦ ℝ) ⊤`) fails
weak-star countable tightness, weak-star sequentiality, and weak-star angelicity. -/
theorem not_hasCountablyTightDualBall_lp_real_infty :
    ¬ HasCountablyTightDualBall (lp (fun _ : ℝ ↦ ℝ) ⊤) ∧
      ¬ HasWeakStarSequentialDualBall (lp (fun _ : ℝ ↦ ℝ) ⊤) ∧
      ¬ HasWeakStarAngelicDual (lp (fun _ : ℝ ↦ ℝ) ⊤) := by
  have hct : ¬ HasCountablyTightDualBall (lp (fun _ : ℝ ↦ ℝ) ⊤) :=
    NormedSpace.not_isCountablyTight_dualClosedBall_lp_real_infty
  have hseq : ¬ HasWeakStarSequentialDualBall (lp (fun _ : ℝ ↦ ℝ) ⊤) := fun h ↦
    hct (hasCountablyTightDualBall_of_hasWeakStarSequentialDualBall h)
  have hang : ¬ HasWeakStarAngelicDual (lp (fun _ : ℝ ↦ ℝ) ⊤) := fun h ↦
    hseq (hasWeakStarSequentialDualBall_of_hasWeakStarAngelicDual h)
  exact ⟨hct, hseq, hang⟩

end Papers.arxiv_2303_02122
