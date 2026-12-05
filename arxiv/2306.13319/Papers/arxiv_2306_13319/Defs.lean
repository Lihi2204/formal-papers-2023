module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Li, Curtis Bright, Vijay Ganesh, "A
   SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem",
   arXiv:2306.13319 (v1), https://arxiv.org/abs/2306.13319, DOI:
   https://doi.org/10.24963/ijcai.2024/210. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.SimpleGraph.KochenSpecker
public import PaperLib.Combinatorics.SimpleGraph.OrderlyGeneration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Background Definitions, Minimal KS Reductions, and SAT Variable Layout

Formalizes Section 2, the minimal-KS graph reduction of Section 4, and Uijlen–Westerbaan
cross-product `VectorAssignment`s from Section 6 of `arxiv-new.tex`
(`arXiv:2306.13319v1`), together with the shared Boolean variable indexing for edge, triangle, and
symmetry-breaking variables used by the SAT encoding and SAT+CAS verification pipeline.

## Main declarations

- `IsVectorSystem`, `isVectorSystem_real_iff_noncollinear`
- `orthogonalityGraph`, `Is010ColorableVectorSystem`, `IsKSVectorSystem`
- `Is010ColorableGraph`, `IsEmbeddableGraph`, `IsKSGraph`
- `exists_ksVectorSystem_iff_exists_ksGraph`, `exists_ksVectorSystem_card_iff_exists_ksGraph_fin`
- `IsSquarefree`, `isSquarefree_iff_isEmpty_injective_hom_cycleGraph_four`
- `IsKSCandidateBase`, `minimalKSGraph_satisfies_AOW`
- `exists_ksGraph_le_iff_exists_minimalKSGraph_le`, `minimum_ks_lower_bound_of_no_candidates`
- `eight_le_card_of_ksVectorSystem`
- `totalKSVars`, `edgeVar`, `triVar`, `lexAuxVar`, `graphOfAssignment`, `assignmentOfGraph`
- `VectorAssignment`, `VectorAssignment.usedEdges`, `VectorAssignment.FreeVertices`,
  `VectorAssignment.IsSingleCenter`, `VectorAssignment.DependsOn`, `VectorAssignment.IsWellFounded`,
  `VectorAssignment.empty`

## Source correspondence

- `arxiv-new.tex:267-290`: `IsVectorSystem`, `orthogonalityGraph`, `Is010ColorableVectorSystem`,
  `IsKSVectorSystem`.
- `arxiv-new.tex:295-332`: `Is010ColorableGraph`, `IsEmbeddableGraph`, `IsKSGraph`,
  `not_embeddable_cycleGraph_four`, `exists_ksVectorSystem_iff_exists_ksGraph`,
  `minimum_ks_lower_bound_of_no_ksGraph_upto`.
- `arxiv-new.tex:349, 379-396`: `eight_le_card_of_ksVectorSystem`, `minimalKSGraph_satisfies_AOW`,
  `exists_ksGraph_le_iff_exists_minimalKSGraph_le`, and SAT variable indexing.
- `arxiv-new.tex:506-514`: `VectorAssignment`, `VectorAssignment.FreeVertices`,
  `VectorAssignment.IsSingleCenter`, `VectorAssignment.IsWellFounded`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.orthogonalityGraphVec`. -/
abbrev orthogonalityGraphVec (𝕜 : Type*) [RCLike 𝕜] {V : Type*} {d : ℕ}
    (f : V → EuclideanSpace 𝕜 (Fin d)) : SimpleGraph V :=
  PaperLib.SimpleGraph.orthogonalityGraphVec 𝕜 f

/-- Compatibility alias for `PaperLib.SimpleGraph.IsUnitVectorSystem`. -/
abbrev IsUnitVectorSystem (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (S : Finset (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  PaperLib.SimpleGraph.IsUnitVectorSystem 𝕜 S

/-- Compatibility alias for `PaperLib.SimpleGraph.Is010Coloring`. -/
abbrev Is010Coloring {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  PaperLib.SimpleGraph.Is010Coloring G c

/-- Compatibility alias for `PaperLib.SimpleGraph.Is010Colorable`. -/
abbrev Is010Colorable {V : Type*} (G : SimpleGraph V) : Prop :=
  PaperLib.SimpleGraph.Is010Colorable G

/-- Compatibility alias for `PaperLib.SimpleGraph.IsVectorSystem010Colorable`. -/
abbrev IsVectorSystem010Colorable (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  PaperLib.SimpleGraph.IsVectorSystem010Colorable 𝕜 S

/-- Compatibility alias for `PaperLib.SimpleGraph.IsKSVectorSystem`. -/
abbrev IsKSVectorSystem (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (S : Finset (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  PaperLib.SimpleGraph.IsKSVectorSystem 𝕜 S

/-- Compatibility alias for `PaperLib.SimpleGraph.IsOrthogonallyEmbeddable`. -/
abbrev IsOrthogonallyEmbeddable {V : Type*} (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsOrthogonallyEmbeddable 𝕜 d G

/-- Compatibility alias for `PaperLib.SimpleGraph.IsKSGraph`. -/
abbrev IsKSGraph {V : Type*} (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsKSGraph 𝕜 d G

/-- Compatibility alias for `PaperLib.SimpleGraph.IsMinimalKSGraph`. -/
abbrev IsMinimalKSGraph {V : Type*} (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsMinimalKSGraph 𝕜 d G

/-- Compatibility alias for `PaperLib.SimpleGraph.IsMinimalUnembeddable`. -/
abbrev IsMinimalUnembeddable {V : Type*} (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsMinimalUnembeddable 𝕜 d G

end SimpleGraph

namespace Papers.arxiv_2306_13319

open SimpleGraph BooleanFunction InnerProductSpace

/-! ### 1. Kochen–Specker Vector Systems and Graphs (Section 2) -/

section Background

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin 3)` is a **vector system** if every
vector lies on the unit sphere and any two distinct vectors in `S` are linearly independent
(non-collinear). -/
abbrev IsVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  SimpleGraph.IsUnitVectorSystem 𝕜 3 S

/-- Definitional expansion of `IsVectorSystem`. -/
theorem isVectorSystem_def (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) :
    IsVectorSystem 𝕜 S = SimpleGraph.IsUnitVectorSystem 𝕜 3 S := by rfl

/-- In `ℝ³`, a finite subset of the unit sphere is a vector system if and only if it contains no
pair of opposite vectors `v = -u` (i.e., distinct points in `S` are non-collinear). -/
theorem isVectorSystem_real_iff_noncollinear
    {S : Finset (EuclideanSpace ℝ (Fin 3))} :
    IsVectorSystem ℝ S ↔
      (∀ v ∈ S, ‖v‖ = 1) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v := by
  rw [isVectorSystem_def, SimpleGraph.IsUnitVectorSystem,
    PaperLib.SimpleGraph.isUnitVectorSystem_iff]
  constructor
  · rintro ⟨hunit, h⟩
    refine ⟨hunit, fun u hu v hv huv hneg ↦ ?_⟩
    have hli := h u hu v hv huv
    have h0 := (LinearIndependent.pair_iff.mp hli) 1 1 (by simp [hneg])
    exact one_ne_zero h0.1
  · rintro ⟨hunit, h⟩
    refine ⟨hunit, fun u hu v hv huv ↦ ?_⟩
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hnorm : ‖a • u‖ = ‖b • v‖ := by
      have heq : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
      simpa [norm_smul, norm_neg] using congrArg norm heq
    rw [norm_smul, norm_smul, hunit u hu, hunit v hv, mul_one, mul_one] at hnorm
    rcases abs_eq_abs.mp hnorm with h_eq | h_eq
    · subst h_eq
      by_cases ha : a = 0
      · exact ⟨ha, ha⟩
      · have hsum : a • (u + v) = 0 := by simpa [smul_add] using hab
        have huv0 : u + v = 0 := (smul_eq_zero_iff_right ha).mp hsum
        exact absurd (eq_neg_of_add_eq_zero_left huv0) (h u hu v hv huv)
    · have hb : b = -a := neg_eq_iff_eq_neg.mp h_eq.symm
      subst hb
      by_cases ha : a = 0
      · simp [ha]
      · have hsum : a • (u - v) = 0 := by
          simpa [sub_eq_add_neg, smul_add, neg_smul] using hab
        have huv0 : u - v = 0 := (smul_eq_zero_iff_right ha).mp hsum
        exact absurd (sub_eq_zero.mp huv0) huv

/-- The **orthogonality graph** of a finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin 3)`:
vertices are `↥S` and distinct vertices are adjacent iff their inner product vanishes. -/
abbrev orthogonalityGraph (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : SimpleGraph ↥S :=
  SimpleGraph.orthogonalityGraphVec 𝕜 Subtype.val

/-- Definitional expansion of `orthogonalityGraph`. -/
theorem orthogonalityGraph_def (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) :
    orthogonalityGraph 𝕜 S = SimpleGraph.orthogonalityGraphVec 𝕜 Subtype.val := by rfl

/-- Adjacency characterization for `orthogonalityGraph`. -/
theorem orthogonalityGraph_adj (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) {u v : ↥S} :
    (orthogonalityGraph 𝕜 S).Adj u v ↔
      u ≠ v ∧ ⟪(u : EuclideanSpace 𝕜 (Fin 3)), v⟫_𝕜 = 0 :=
  PaperLib.SimpleGraph.orthogonalityGraphVec_adj (Subtype.val : ↥S → EuclideanSpace 𝕜 (Fin 3))

/-- A vector system `S` in `EuclideanSpace 𝕜 (Fin 3)` is **010-colorable** if its points admit a
`{0, 1}`-coloring with no adjacent orthogonal `1`s and no all-`0` pairwise orthogonal triple. -/
abbrev Is010ColorableVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  SimpleGraph.IsVectorSystem010Colorable 𝕜 S

/-- Definitional expansion of `Is010ColorableVectorSystem`. -/
theorem is010ColorableVectorSystem_def (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) :
    Is010ColorableVectorSystem 𝕜 S = SimpleGraph.IsVectorSystem010Colorable 𝕜 S := by rfl

/-- Characterization of `Is010ColorableVectorSystem` via `orthogonalityGraph`. -/
theorem is010ColorableVectorSystem_iff_orthogonalityGraphVec (𝕜 : Type*) [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    Is010ColorableVectorSystem 𝕜 S ↔ (orthogonalityGraph 𝕜 S).Is010Colorable :=
  PaperLib.SimpleGraph.isVectorSystem010Colorable_iff_orthogonalityGraphVec

/-- A finite set `S` of vectors in `EuclideanSpace 𝕜 (Fin 3)` is a **KS vector system** if it is
a vector system that is not `010`-colorable. -/
abbrev IsKSVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  SimpleGraph.IsKSVectorSystem 𝕜 3 S

/-- Definitional expansion of `IsKSVectorSystem`. -/
theorem isKSVectorSystem_def (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) :
    IsKSVectorSystem 𝕜 S = SimpleGraph.IsKSVectorSystem 𝕜 3 S := by rfl

/-- Characterization of `IsKSVectorSystem`. -/
theorem isKSVectorSystem_iff (𝕜 : Type*) [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsKSVectorSystem 𝕜 S ↔ IsVectorSystem 𝕜 S ∧ ¬ Is010ColorableVectorSystem 𝕜 S :=
  PaperLib.SimpleGraph.isKSVectorSystem_three_iff

/-- A graph `G` is **010-colorable** if it admits a Boolean vertex coloring with no adjacent `true`
vertices and no all-`false` triangle. -/
abbrev Is010ColorableGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Is010Colorable

/-- Definitional expansion of `Is010ColorableGraph`. -/
theorem is010ColorableGraph_def {V : Type*} (G : SimpleGraph V) :
    Is010ColorableGraph G = G.Is010Colorable := by rfl

/-- Characterization of `Is010ColorableGraph`. -/
theorem is010ColorableGraph_iff {V : Type*} {G : SimpleGraph V} :
    Is010ColorableGraph G ↔ ∃ c : V → Bool, G.Is010Coloring c :=
  PaperLib.SimpleGraph.is010Colorable_iff

/-- A graph `G` is **embeddable** in `EuclideanSpace 𝕜 (Fin 3)` if its vertices map to pairwise
linearly independent unit vectors sending adjacent vertices to orthogonal vectors (equivalently for
finite graphs, `G` embeds into the orthogonality graph of a vector system). -/
abbrev IsEmbeddableGraph (𝕜 : Type*) [RCLike 𝕜] {V : Type*}
    (G : SimpleGraph V) : Prop :=
  G.IsOrthogonallyEmbeddable 𝕜 3

/-- Definitional expansion of `IsEmbeddableGraph`. -/
theorem isEmbeddableGraph_def (𝕜 : Type*) [RCLike 𝕜] {V : Type*} (G : SimpleGraph V) :
    IsEmbeddableGraph 𝕜 G = G.IsOrthogonallyEmbeddable 𝕜 3 := by rfl

/-- Characterization of `IsEmbeddableGraph` via unit vectors. -/
theorem isEmbeddableGraph_iff (𝕜 : Type*) [RCLike 𝕜] {V : Type*} {G : SimpleGraph V} :
    IsEmbeddableGraph 𝕜 G ↔
      ∃ f : V → EuclideanSpace 𝕜 (Fin 3),
        (∀ v, ‖f v‖ = 1) ∧
        (∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) ∧
        ∀ u v, G.Adj u v → ⟪f u, f v⟫_𝕜 = 0 :=
  PaperLib.SimpleGraph.isOrthogonallyEmbeddable_iff

/-- Characterization of `IsEmbeddableGraph` via nonzero vectors (without normalization). -/
theorem isEmbeddableGraph_iff_nonzero (𝕜 : Type*) [RCLike 𝕜] {V : Type*}
    {G : SimpleGraph V} :
    IsEmbeddableGraph 𝕜 G ↔
      ∃ f : V → EuclideanSpace 𝕜 (Fin 3),
        (∀ v, f v ≠ 0) ∧
        (∀ u v, u ≠ v → LinearIndependent 𝕜 ![f u, f v]) ∧
        ∀ u v, G.Adj u v → ⟪f u, f v⟫_𝕜 = 0 :=
  PaperLib.SimpleGraph.isOrthogonallyEmbeddable_iff_nonzero

/-- A finite graph is embeddable iff it admits an injective homomorphism into the orthogonality
graph of some vector system. -/
theorem isEmbeddableGraph_iff_subgraph_orthogonalityGraph (𝕜 : Type*) [RCLike 𝕜]
    {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsEmbeddableGraph 𝕜 G ↔
      ∃ (S : Finset (EuclideanSpace 𝕜 (Fin 3)))
        (φ : G →g orthogonalityGraph 𝕜 S),
        IsVectorSystem 𝕜 S ∧ Function.Injective φ :=
  PaperLib.SimpleGraph.isOrthogonallyEmbeddable_iff_exists_subgraph_orthogonalityGraph

/-- A graph `G` is a **KS graph** over `𝕜` in dimension `3` if it is orthogonally embeddable and
not `010`-colorable. -/
abbrev IsKSGraph (𝕜 : Type*) [RCLike 𝕜] {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsKSGraph 𝕜 3

/-- Definitional expansion of `IsKSGraph`. -/
theorem isKSGraph_def (𝕜 : Type*) [RCLike 𝕜] {V : Type*} (G : SimpleGraph V) :
    IsKSGraph 𝕜 G = G.IsKSGraph 𝕜 3 := by rfl

/-- Characterization of `IsKSGraph`. -/
theorem isKSGraph_iff (𝕜 : Type*) [RCLike 𝕜] {V : Type*} {G : SimpleGraph V} :
    IsKSGraph 𝕜 G ↔ IsEmbeddableGraph 𝕜 G ∧ ¬ Is010ColorableGraph G :=
  PaperLib.SimpleGraph.isKSGraph_three_iff

/-- The `4`-cycle `C_4` is not embeddable in dimension `3` over `ℝ` or `ℂ`. -/
theorem not_embeddable_cycleGraph_four (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsEmbeddableGraph 𝕜 (cycleGraph 4) :=
  PaperLib.SimpleGraph.not_isOrthogonallyEmbeddable_cycleGraph_four 𝕜

/-- **Observation (Section 2)**: There exists a `3`-dimensional KS vector system over `𝕜` if and
only if there exists a finite `3`-dimensional KS graph over `𝕜`. -/
theorem exists_ksVectorSystem_iff_exists_ksGraph.{u, v} (𝕜 : Type u) [RCLike 𝕜] :
    (∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), IsKSVectorSystem 𝕜 S) ↔
      ∃ (V : Type v), Finite V ∧ ∃ G : SimpleGraph V, IsKSGraph 𝕜 G :=
  PaperLib.SimpleGraph.exists_isKSVectorSystem_iff_exists_isKSGraph 𝕜 3

/-- Cardinality correspondence: there exists a KS vector system of size `n` in `𝕜³` if and only if
there exists a KS graph on `Fin n`. -/
theorem exists_ksVectorSystem_card_iff_exists_ksGraph_fin (𝕜 : Type*) [RCLike 𝕜]
    (n : ℕ) :
    (∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), S.card = n ∧ IsKSVectorSystem 𝕜 S) ↔
      ∃ G : SimpleGraph (Fin n), IsKSGraph 𝕜 G :=
  PaperLib.SimpleGraph.exists_isKSVectorSystem_card_iff_exists_isKSGraph_fin 𝕜 3 n

/-- Nonexistence of KS graphs on `Fin n` rules out KS vector systems of size `n`. -/
theorem no_ksVectorSystem_of_no_ksGraph_fin (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (h : ¬ ∃ G : SimpleGraph (Fin n), IsKSGraph 𝕜 G)
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) :
    S.card ≠ n := by
  intro hcard
  exact h ((exists_ksVectorSystem_card_iff_exists_ksGraph_fin 𝕜 n).mp ⟨S, hcard, hS⟩)

/-- **Minimum KS lower bound principle**: if no KS graph exists on `Fin m` for any `m ≤ N`, then
every `3`-dimensional KS vector system has cardinality at least `N + 1`. -/
theorem minimum_ks_lower_bound_of_no_ksGraph_upto (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)
    (h : ∀ m ≤ N, ¬ ∃ G : SimpleGraph (Fin m), IsKSGraph 𝕜 G)
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) :
    N + 1 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  exact no_ksVectorSystem_of_no_ksGraph_fin 𝕜 S.card (h S.card hle) hS rfl

/-- Unconditional `8`-vertex lower bound for `3`-dimensional KS vector systems (Arends–Ouaknine–
Wampler / Section 3). -/
theorem eight_le_card_of_ksVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) :
    8 ≤ S.card :=
  PaperLib.SimpleGraph.eight_le_card_of_isKSVectorSystem hS

end Background

/-! ### 2. Minimal KS Graphs and Arends–Ouaknine–Wampler Properties (Section 4) -/

section MinimalKS

/-- A simple graph `G` is **squarefree** (`C_4`-free) if it contains no `4`-cycle
`a - b - c - d - a` with `a ≠ c` and `b ≠ d`. -/
def IsSquarefree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a

/-- Definitional expansion of `IsSquarefree`. -/
theorem isSquarefree_def {V : Type*} (G : SimpleGraph V) :
    IsSquarefree G =
      (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a) := by
  rfl

/-- Logical characterization of `IsSquarefree`. -/
theorem isSquarefree_iff {V : Type*} {G : SimpleGraph V} :
    IsSquarefree G ↔
      ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
  exact Iff.rfl

/-- Graph isomorphisms preserve `IsSquarefree`. -/
theorem Iso.isSquarefree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsSquarefree G ↔ IsSquarefree H := by
  constructor
  · intro hG a b c d hac hbd hab hbc hcd hda
    exact hG (e.symm a) (e.symm b) (e.symm c) (e.symm d)
      (e.symm.injective.ne hac) (e.symm.injective.ne hbd)
      (e.symm.map_rel_iff.mpr hab) (e.symm.map_rel_iff.mpr hbc)
      (e.symm.map_rel_iff.mpr hcd) (e.symm.map_rel_iff.mpr hda)
  · intro hH a b c d hac hbd hab hbc hcd hda
    exact hH (e a) (e b) (e c) (e d)
      (e.injective.ne hac) (e.injective.ne hbd)
      (e.map_rel_iff.mpr hab) (e.map_rel_iff.mpr hbc)
      (e.map_rel_iff.mpr hcd) (e.map_rel_iff.mpr hda)

/-- Equivalence between `IsSquarefree G` and having no injective homomorphism from `cycleGraph 4`.
-/
theorem isSquarefree_iff_isEmpty_injective_hom_cycleGraph_four {V : Type*}
    {G : SimpleGraph V} :
    IsSquarefree G ↔ IsEmpty { f : cycleGraph 4 →g G // Function.Injective f } := by
  constructor
  · intro hsq
    refine ⟨fun ⟨f, hf⟩ ↦ hsq (f 0) (f 1) (f 2) (f 3) (hf.ne (by decide))
      (hf.ne (by decide)) (f.map_adj (by decide)) (f.map_adj (by decide))
      (f.map_adj (by decide)) (f.map_adj (by decide))⟩
  · rintro ⟨hempty⟩ a b c d hac hbd hab hbc hcd hda
    have hab_ne : a ≠ b := hab.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hcd_ne : c ≠ d := hcd.ne
    have hda_ne : d ≠ a := hda.ne
    let toFun : Fin 4 → V := ![a, b, c, d]
    have hinj : Function.Injective toFun := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact absurd (by simpa [toFun] using hij) hab_ne
        | exact absurd (by simpa [toFun] using hij) hac
        | exact absurd (by simpa [toFun] using hij) hda_ne.symm
        | exact absurd (by simpa [toFun] using hij) hab_ne.symm
        | exact absurd (by simpa [toFun] using hij) hbc_ne
        | exact absurd (by simpa [toFun] using hij) hbd
        | exact absurd (by simpa [toFun] using hij) hac.symm
        | exact absurd (by simpa [toFun] using hij) hbc_ne.symm
        | exact absurd (by simpa [toFun] using hij) hcd_ne
        | exact absurd (by simpa [toFun] using hij) hda_ne
        | exact absurd (by simpa [toFun] using hij) hbd.symm
        | exact absurd (by simpa [toFun] using hij) hcd_ne.symm
    let φ : cycleGraph 4 →g G :=
      { toFun := toFun
        map_rel' := fun {i j} hij ↦ by
          fin_cases i <;> fin_cases j
          all_goals first
            | exact absurd hij (by decide)
            | exact hab
            | exact hab.symm
            | exact hbc
            | exact hbc.symm
            | exact hcd
            | exact hcd.symm
            | exact hda
            | exact hda.symm }
    exact hempty ⟨φ, hinj⟩

/-- Every orthogonally embeddable graph in dimension `3` is squarefree. -/
theorem isSquarefree_of_embeddable {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    {G : SimpleGraph V} (hG : IsEmbeddableGraph 𝕜 G) : IsSquarefree G :=
  fun _ _ _ _ hac hbd hab hbc hcd ↦
    PaperLib.SimpleGraph.IsOrthogonallyEmbeddable.squarefree hG hac hbd hab hbc hcd

/-- The four base SAT-encoded properties of a **KS candidate** (Section 4, lines 381–386):
squarefreeness, minimum degree `3`, every vertex in a triangle, and non-`010`-colorability. -/
def IsKSCandidateBase {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsSquarefree G ∧
    (∀ [DecidableRel G.Adj] (v : V), 3 ≤ G.degree v) ∧
    (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ∧
    ¬ G.Is010Colorable

/-- Definitional expansion of `IsKSCandidateBase`. -/
theorem isKSCandidateBase_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsKSCandidateBase G =
      (IsSquarefree G ∧
        (∀ [DecidableRel G.Adj] (v : V), 3 ≤ G.degree v) ∧
        (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ∧
        ¬ G.Is010Colorable) := by rfl

/-- Logical characterization of `IsKSCandidateBase`. -/
theorem isKSCandidateBase_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsKSCandidateBase G ↔
      IsSquarefree G ∧
        (∀ [DecidableRel G.Adj] (v : V), 3 ≤ G.degree v) ∧
        (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ∧
        ¬ G.Is010Colorable := Iff.rfl

/-- Graph isomorphisms preserve `IsKSCandidateBase`. -/
theorem Iso.isKSCandidateBase_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsKSCandidateBase G ↔ IsKSCandidateBase H := by
  classical
  constructor
  · rintro ⟨hsq, hdeg, htri, hnc⟩
    refine ⟨(Iso.isSquarefree_iff e).mp hsq, ?_, ?_,
      fun hc ↦ hnc ((PaperLib.SimpleGraph.Iso.is010Colorable_iff e).mpr hc)⟩
    · intro _ w
      have hsub := hdeg (e.symm w)
      have hcard : H.degree w = G.degree (e.symm w) := (e.symm.degree_eq w).symm
      exact hcard ▸ hsub
    · intro w
      obtain ⟨a, b, ha, hb, hab⟩ := htri (e.symm w)
      exact ⟨e a, e b, e.apply_symm_apply w ▸ e.map_rel_iff.mpr ha,
        e.apply_symm_apply w ▸ e.map_rel_iff.mpr hb, e.map_rel_iff.mpr hab⟩
  · rintro ⟨hsq, hdeg, htri, hnc⟩
    refine ⟨(Iso.isSquarefree_iff e).mpr hsq, ?_, ?_,
      fun hc ↦ hnc ((PaperLib.SimpleGraph.Iso.is010Colorable_iff e).mp hc)⟩
    · intro _ v
      have hsub := hdeg (e v)
      have hcard : G.degree v = H.degree (e v) := (e.degree_eq v).symm
      exact hcard ▸ hsub
    · intro v
      obtain ⟨a, b, ha, hb, hab⟩ := htri (e v)
      exact ⟨e.symm a, e.symm b, e.symm_apply_apply v ▸ e.symm.map_rel_iff.mpr ha,
        e.symm_apply_apply v ▸ e.symm.map_rel_iff.mpr hb, e.symm.map_rel_iff.mpr hab⟩

/-- **Arends–Ouaknine–Wampler (2011) characterization (Section 4)**: every finite minimal KS graph
satisfies all four base KS candidate conditions (`IsKSCandidateBase`). -/
theorem minimalKSGraph_satisfies_AOW {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsMinimalKSGraph 𝕜 3) : IsKSCandidateBase G := by
  have hG' := PaperLib.SimpleGraph.isMinimalKSGraph_iff.mp hG
  have hks := PaperLib.SimpleGraph.isKSGraph_three_iff.mp hG'.1
  exact ⟨isSquarefree_of_embeddable hks.1,
    fun {_} v ↦ PaperLib.SimpleGraph.IsMinimalKSGraph.three_le_degree hG v,
    fun v ↦ PaperLib.SimpleGraph.IsMinimalKSGraph.exists_triangle hG v, hks.2⟩

/-- Reduction of the search for KS graphs of size `≤ N` to minimal KS graphs on `Fin m` (`m ≤ N`):
every finite KS graph contains a minimal KS subgraph on at most as many vertices. -/
theorem exists_ksGraph_le_iff_exists_minimalKSGraph_le (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    (∃ m ≤ N, ∃ G : SimpleGraph (Fin m), IsKSGraph 𝕜 G) ↔
      ∃ m ≤ N, ∃ G : SimpleGraph (Fin m), G.IsMinimalKSGraph 𝕜 3 := by
  constructor
  · rintro ⟨m, hm, G, hG⟩
    obtain ⟨H, hH⟩ := PaperLib.SimpleGraph.IsKSGraph.exists_isMinimalKSGraph_subgraph hG
    have hH' := PaperLib.SimpleGraph.isMinimalKSGraph_iff.mp hH
    classical
    let k := Fintype.card H.verts
    have hk_le : k ≤ m := by
      simpa [k] using Fintype.card_subtype_le (p := fun v : Fin m ↦ v ∈ H.verts)
    let e : H.verts ≃ Fin k := Fintype.equivFin H.verts
    let H' : SimpleGraph (Fin k) := H.coe.map e.toEmbedding
    have hiso : H.coe ≃g H' := Iso.map e H.coe
    have hH'_min : H'.IsMinimalKSGraph 𝕜 3 := by
      rw [SimpleGraph.IsMinimalKSGraph, PaperLib.SimpleGraph.isMinimalKSGraph_iff]
      refine ⟨(PaperLib.SimpleGraph.Iso.isKSGraph_iff hiso).mp hH'.1, fun K hK hK_ks ↦ ?_⟩
      let K₀ : H.coe.Subgraph := K.comap hiso.toHom
      have hK₀_ne : K₀ ≠ ⊤ := by
        intro htop
        apply hK
        ext u v
        · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
          have hmem : hiso.symm u ∈ K₀.verts := htop ▸ Set.mem_univ _
          simpa [K₀] using hmem
        · simp only [Subgraph.top_adj]
          refine ⟨K.adj_sub, fun huv ↦ ?_⟩
          have hadj : K₀.Adj (hiso.symm u) (hiso.symm v) := by
            rw [htop]
            simpa [Subgraph.top_adj] using (hiso.symm.map_rel_iff.mpr huv)
          exact (by simpa [K₀] using hadj : _ ∧ K.Adj u v).2
      let eK : K₀.coe ≃g K.coe :=
        { toFun := fun x ↦ ⟨hiso x.1, x.2⟩
          invFun := fun y ↦ ⟨hiso.symm y.1, by simp [K₀]⟩
          left_inv := fun x ↦ Subtype.ext (hiso.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (hiso.apply_symm_apply y.1)
          map_rel_iff' := by
            intro x y
            simp only [Subgraph.coe_adj, K₀, Subgraph.comap_adj]
            exact ⟨fun h ↦ ⟨hiso.map_rel_iff.mp (K.adj_sub h), h⟩, And.right⟩ }
      exact hH'.2 K₀ hK₀_ne ((PaperLib.SimpleGraph.Iso.isKSGraph_iff eK).mpr hK_ks)
    exact ⟨k, hk_le.trans hm, H', hH'_min⟩
  · rintro ⟨m, hm, G, hG⟩
    exact ⟨m, hm, G, (PaperLib.SimpleGraph.isMinimalKSGraph_iff.mp hG).1⟩

/-- If every canonical KS candidate (`IsKSCandidateBase` + `IsCanonicalOrderly`) of order
`8 ≤ m ≤ N` is unembeddable in `𝕜³`, then every `3`-dimensional KS vector system has cardinality
at least `N + 1`. -/
theorem minimum_ks_lower_bound_of_no_candidates (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)
    (hN : ∀ m, 8 ≤ m → m ≤ N →
      ∀ G : SimpleGraph (Fin m), IsKSCandidateBase G → G.IsCanonicalOrderly →
        ¬ IsEmbeddableGraph 𝕜 G)
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) :
    N + 1 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  obtain ⟨G₀, hG₀⟩ := (exists_ksVectorSystem_card_iff_exists_ksGraph_fin 𝕜 S.card).mp ⟨S, rfl, hS⟩
  obtain ⟨m, hm, G₁, hG₁_min⟩ :=
    (exists_ksGraph_le_iff_exists_minimalKSGraph_le 𝕜 S.card).mp ⟨S.card, le_rfl, G₀, hG₀⟩
  have hG₁_ks := (PaperLib.SimpleGraph.isMinimalKSGraph_iff.mp hG₁_min).1
  have hm8 : 8 ≤ m := by
    simpa using PaperLib.SimpleGraph.eight_le_card_of_isKSGraph hG₁_ks
  obtain ⟨G₂, ⟨e⟩, hG₂_can⟩ := (SimpleGraph.existsUnique_iso_isCanonicalOrderly G₁).exists
  have hG₂_base : IsKSCandidateBase G₂ :=
    (Iso.isKSCandidateBase_iff e).mp (minimalKSGraph_satisfies_AOW hG₁_min)
  have hG₂_emb : IsEmbeddableGraph 𝕜 G₂ :=
    (PaperLib.SimpleGraph.Iso.isOrthogonallyEmbeddable_iff e).mp
      (PaperLib.SimpleGraph.isKSGraph_three_iff.mp hG₁_ks).1
  exact hN m hm8 (hm.trans hle) G₂ hG₂_base hG₂_can hG₂_emb

end MinimalKS

/-! ### 3. Shared SAT Variable Layout for `SimpleGraph (Fin n)` (Section 4) -/

section SATVariables

/-- Unordered pairs `{i, j}` of distinct vertices in `Fin n`, with cardinality `n.choose 2`. -/
abbrev EdgePair (n : ℕ) : Type := ↥((Finset.univ : Finset (Fin n)).powersetCard 2)

/-- Unordered triples `{i, j, k}` of pairwise distinct vertices in `Fin n`, with cardinality
`n.choose 3`. -/
abbrev TriTriple (n : ℕ) : Type := ↥((Finset.univ : Finset (Fin n)).powersetCard 3)

/-- Auxiliary variable index for Knuth's lexicographic encoding across all `n.choose 2` unordered
vertex pairs and `n - 3` intermediate steps. -/
abbrev LexAuxPair (n : ℕ) : Type := EdgePair n × Fin (n - 3)

/-- Cardinality of `EdgePair n` is `n.choose 2`. -/
theorem card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n.choose 2 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `TriTriple n` is `n.choose 3`. -/
theorem card_triTriple (n : ℕ) : Fintype.card (TriTriple n) = n.choose 3 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `LexAuxPair n` is `n.choose 2 * (n - 3)`. -/
theorem card_lexAuxPair (n : ℕ) : Fintype.card (LexAuxPair n) = n.choose 2 * (n - 3) := by
  rw [Fintype.card_prod, card_edgePair, Fintype.card_fin]

/-- Total number of Boolean variables in the order-`n` SAT encoding: `n.choose 2` edge variables,
`n.choose 3` triangle Tseitin variables, and `n.choose 2 * (n - 3)` lexicographic auxiliary
variables. -/
def totalKSVars (n : ℕ) : ℕ :=
  n.choose 2 + n.choose 3 + n.choose 2 * (n - 3)

/-- Definitional expansion of `totalKSVars`. -/
theorem totalKSVars_def (n : ℕ) :
    totalKSVars n = n.choose 2 + n.choose 3 + n.choose 2 * (n - 3) := by rfl

/-- Total variable cardinality identity for `EdgePair n ⊕ TriTriple n ⊕ LexAuxPair n`. -/
theorem card_ksVarSum (n : ℕ) :
    Fintype.card ((EdgePair n ⊕ TriTriple n) ⊕ LexAuxPair n) = totalKSVars n := by
  simp only [Fintype.card_sum, card_edgePair, card_triTriple, card_lexAuxPair, totalKSVars]

/-- Canonical equivalence between the disjoint union of edge variables, triangle variables, and
lex-auxiliary variables and `Fin (totalKSVars n)`. -/
noncomputable def ksVarEquiv (n : ℕ) :
    ((EdgePair n ⊕ TriTriple n) ⊕ LexAuxPair n) ≃ Fin (totalKSVars n) :=
  Fintype.equivFinOfCardEq (card_ksVarSum n)

/-- Canonical `EdgePair n` element for distinct `i ≠ j`. -/
def mkEdgePair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : EdgePair n :=
  ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩⟩

/-- Underlying vertex pair of `mkEdgePair hij`. -/
@[simp, grind =]
theorem mkEdgePair_coe {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (mkEdgePair hij).1 = {i, j} := by rfl

/-- Symmetry of `mkEdgePair`: `mkEdgePair hij = mkEdgePair hij.symm`. -/
theorem mkEdgePair_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    mkEdgePair hij = mkEdgePair hij.symm := by
  ext1
  exact Finset.pair_comm i j

/-- Canonical `TriTriple n` element for pairwise distinct `i, j, k`. -/
def mkTriTriple {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TriTriple n :=
  ⟨{i, j, k}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]⟩⟩

/-- Underlying vertex triple of `mkTriTriple`. -/
@[simp, grind =]
theorem mkTriTriple_coe {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (mkTriTriple hij hik hjk).1 = {i, j, k} := by rfl

/-- Permutation invariance of `mkTriTriple` in the first two arguments. -/
theorem mkTriTriple_swap_left {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mkTriTriple hij hik hjk = mkTriTriple hij.symm hjk hik := by
  ext1
  exact Finset.insert_comm i j {k}

/-- Permutation invariance of `mkTriTriple` in the last two arguments. -/
theorem mkTriTriple_swap_right {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mkTriTriple hij hik hjk = mkTriTriple hik hij hjk.symm := by
  ext1
  exact congrArg (insert i) (Finset.pair_comm j k)

/-- Boolean variable index `e_{ij}` for distinct `i ≠ j` in `Fin (totalKSVars n)`. -/
noncomputable def edgeVar {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin (totalKSVars n) :=
  ksVarEquiv n (.inl (.inl (mkEdgePair hij)))

/-- Definitional expansion of `edgeVar`. -/
theorem edgeVar_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    edgeVar hij = ksVarEquiv n (.inl (.inl (mkEdgePair hij))) := by rfl

/-- Symmetry of the undirected edge variable index: `edgeVar hij = edgeVar hij.symm`. -/
theorem edgeVar_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    edgeVar hij = edgeVar hij.symm := by
  rw [edgeVar, mkEdgePair_comm hij, edgeVar]

/-- Applying `(ksVarEquiv n).symm` to `edgeVar hij` recovers `mkEdgePair hij`. -/
@[simp]
theorem ksVarEquiv_symm_edgeVar {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ksVarEquiv n).symm (edgeVar hij) = .inl (.inl (mkEdgePair hij)) :=
  Equiv.symm_apply_apply _ _

/-- Boolean variable index `t_{ijk}` for pairwise distinct `i, j, k` in `Fin (totalKSVars n)`. -/
noncomputable def triVar {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin (totalKSVars n) :=
  ksVarEquiv n (.inl (.inr (mkTriTriple hij hik hjk)))

/-- Definitional expansion of `triVar`. -/
theorem triVar_def {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triVar hij hik hjk = ksVarEquiv n (.inl (.inr (mkTriTriple hij hik hjk))) := by rfl

/-- Permutation congruence for `triVar`: unordered triples with equal `Finset`s yield equal
triangle variable indices. -/
theorem triVar_congr {n : ℕ} {i j k i' j' k' : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (hset : ({i, j, k} : Finset (Fin n)) = {i', j', k'}) :
    triVar hij hik hjk = triVar hij' hik' hjk' := by
  have hmk : mkTriTriple hij hik hjk = mkTriTriple hij' hik' hjk' := Subtype.ext hset
  rw [triVar_def, hmk, ← triVar_def]

/-- Applying `(ksVarEquiv n).symm` to `triVar` recovers `mkTriTriple`. -/
@[simp]
theorem ksVarEquiv_symm_triVar {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (ksVarEquiv n).symm (triVar hij hik hjk) = .inl (.inr (mkTriTriple hij hik hjk)) :=
  Equiv.symm_apply_apply _ _

/-- Boolean variable index for the `r`-th Knuth lexicographic auxiliary variable associated to
unordered pair `{i, j}`. -/
noncomputable def lexAuxVar {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    Fin (totalKSVars n) :=
  ksVarEquiv n (.inr (mkEdgePair hij, r))

/-- Definitional expansion of `lexAuxVar`. -/
theorem lexAuxVar_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    lexAuxVar hij r = ksVarEquiv n (.inr (mkEdgePair hij, r)) := by rfl

/-- Symmetry of `lexAuxVar` in the vertex pair `{i, j}`. -/
theorem lexAuxVar_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    lexAuxVar hij r = lexAuxVar hij.symm r := by
  rw [lexAuxVar_def, mkEdgePair_comm hij, ← lexAuxVar_def]

/-- Applying `(ksVarEquiv n).symm` to `lexAuxVar hij r` recovers `(mkEdgePair hij, r)`. -/
@[simp]
theorem ksVarEquiv_symm_lexAuxVar {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    (ksVarEquiv n).symm (lexAuxVar hij r) = .inr (mkEdgePair hij, r) :=
  Equiv.symm_apply_apply _ _

/-- Auxiliary lexicographic variables are distinct from all edge variables. -/
theorem lexAuxVar_ne_edgeVar {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (r : Fin (n - 3)) :
    lexAuxVar hij r ≠ edgeVar hab := by
  intro h
  have h' := congrArg (ksVarEquiv n).symm h
  simp only [ksVarEquiv_symm_lexAuxVar, ksVarEquiv_symm_edgeVar] at h'
  cases h'

/-- Auxiliary lexicographic variables are distinct from all triangle variables. -/
theorem lexAuxVar_ne_triVar {n : ℕ} {i j a b c : Fin n} (hij : i ≠ j)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : Fin (n - 3)) :
    lexAuxVar hij r ≠ triVar hab hac hbc := by
  intro h
  have h' := congrArg (ksVarEquiv n).symm h
  simp only [ksVarEquiv_symm_lexAuxVar, ksVarEquiv_symm_triVar] at h'
  cases h'

/-- Injectivity of `edgeVar` as a function of `EdgePair n`. -/
theorem edgeVar_injective {n : ℕ} :
    Function.Injective (fun p : EdgePair n ↦ ksVarEquiv n (.inl (.inl p))) := by
  intro p₁ p₂ h
  have := (ksVarEquiv n).injective h
  cases this
  rfl

/-- Positive or negative edge literal for distinct vertices `i ≠ j`. -/
noncomputable def edgeLit {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool) :
    Literal (totalKSVars n) :=
  ⟨edgeVar hij, pol⟩

/-- Definitional expansion of `edgeLit`. -/
theorem edgeLit_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool) :
    edgeLit hij pol = ⟨edgeVar hij, pol⟩ := by rfl

/-- Variable index of `edgeLit hij pol`. -/
@[simp, grind =]
theorem edgeLit_var {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool) :
    (edgeLit hij pol).var = edgeVar hij := by rfl

/-- Polarity of `edgeLit hij pol`. -/
@[simp, grind =]
theorem edgeLit_polarity {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool) :
    (edgeLit hij pol).polarity = pol := by rfl

/-- Evaluation of `edgeLit hij pol` on `τ`. -/
@[simp, grind =]
theorem edgeLit_eval {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool)
    (τ : Fin (totalKSVars n) → Bool) :
    (edgeLit hij pol).eval τ = (τ (edgeVar hij) == pol) := by
  rw [edgeLit, Literal.eval_def]

/-- Evaluating a positive edge literal returns `τ (edgeVar hij)`. -/
theorem edgeLit_eval_true {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (τ : Fin (totalKSVars n) → Bool) :
    (edgeLit hij true).eval τ = τ (edgeVar hij) := by
  simp

/-- Evaluating a negated edge literal returns `!τ (edgeVar hij)`. -/
theorem edgeLit_eval_false {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (τ : Fin (totalKSVars n) → Bool) :
    (edgeLit hij false).eval τ = !τ (edgeVar hij) := by
  simp

/-- Symmetry of `edgeLit`: swapping `i` and `j` yields the exact same literal. -/
theorem edgeLit_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (pol : Bool) :
    edgeLit hij pol = edgeLit hij.symm pol := by
  rw [edgeLit, edgeVar_comm hij, edgeLit]

/-- Positive or negative triangle literal for pairwise distinct `i, j, k`. -/
noncomputable def triLit {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (pol : Bool) :
    Literal (totalKSVars n) :=
  ⟨triVar hij hik hjk, pol⟩

/-- Definitional expansion of `triLit`. -/
theorem triLit_def {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (pol : Bool) :
    triLit hij hik hjk pol = ⟨triVar hij hik hjk, pol⟩ := by rfl

/-- Variable index of `triLit`. -/
@[simp, grind =]
theorem triLit_var {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (pol : Bool) :
    (triLit hij hik hjk pol).var = triVar hij hik hjk := by rfl

/-- Polarity of `triLit`. -/
@[simp, grind =]
theorem triLit_polarity {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (pol : Bool) :
    (triLit hij hik hjk pol).polarity = pol := by rfl

/-- Evaluation of `triLit` on `τ`. -/
@[simp, grind =]
theorem triLit_eval {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (pol : Bool) (τ : Fin (totalKSVars n) → Bool) :
    (triLit hij hik hjk pol).eval τ = (τ (triVar hij hik hjk) == pol) := by
  rw [triLit, Literal.eval_def]

/-- Evaluating a positive triangle literal returns `τ (triVar hij hik hjk)`. -/
theorem triLit_eval_true {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (τ : Fin (totalKSVars n) → Bool) :
    (triLit hij hik hjk true).eval τ = τ (triVar hij hik hjk) := by
  simp

/-- Evaluating a negated triangle literal returns `!τ (triVar hij hik hjk)`. -/
theorem triLit_eval_false {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (τ : Fin (totalKSVars n) → Bool) :
    (triLit hij hik hjk false).eval τ = !τ (triVar hij hik hjk) := by
  simp

/-- Positive or negative lexicographic auxiliary literal. -/
noncomputable def lexAuxLit {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3))
    (pol : Bool) : Literal (totalKSVars n) :=
  ⟨lexAuxVar hij r, pol⟩

/-- Definitional expansion of `lexAuxLit`. -/
theorem lexAuxLit_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) (pol : Bool) :
    lexAuxLit hij r pol = ⟨lexAuxVar hij r, pol⟩ := by rfl

/-- Variable index of `lexAuxLit`. -/
@[simp, grind =]
theorem lexAuxLit_var {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) (pol : Bool) :
    (lexAuxLit hij r pol).var = lexAuxVar hij r := by rfl

/-- Polarity of `lexAuxLit`. -/
@[simp, grind =]
theorem lexAuxLit_polarity {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) (pol : Bool) :
    (lexAuxLit hij r pol).polarity = pol := by rfl

/-- Evaluation of `lexAuxLit` on `τ`. -/
@[simp, grind =]
theorem lexAuxLit_eval {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) (pol : Bool)
    (τ : Fin (totalKSVars n) → Bool) :
    (lexAuxLit hij r pol).eval τ = (τ (lexAuxVar hij r) == pol) := by
  rw [lexAuxLit, Literal.eval_def]

/-- Simple graph on `Fin n` extracted from a Boolean assignment `τ : Fin (totalKSVars n) → Bool`:
distinct vertices `u ≠ v` are adjacent iff `τ (edgeVar huv) = true`. -/
def graphOfAssignment {n : ℕ} (τ : Fin (totalKSVars n) → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ huv : u ≠ v, τ (edgeVar huv) = true
  symm.symm _ _ h := ⟨h.1.symm, (edgeVar_comm h.1).symm ▸ h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `graphOfAssignment`. -/
theorem graphOfAssignment_def {n : ℕ} (τ : Fin (totalKSVars n) → Bool) :
    (graphOfAssignment τ).Adj = fun u v ↦ ∃ huv : u ≠ v, τ (edgeVar huv) = true := by rfl

/-- General adjacency characterization for `graphOfAssignment` without pre-supplying `u ≠ v`. -/
theorem graphOfAssignment_adj_iff {n : ℕ} (τ : Fin (totalKSVars n) → Bool) (u v : Fin n) :
    (graphOfAssignment τ).Adj u v ↔ ∃ huv : u ≠ v, τ (edgeVar huv) = true := by exact Iff.rfl

/-- Adjacency characterization for `graphOfAssignment`. -/
@[simp]
theorem graphOfAssignment_adj {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    {u v : Fin n} (huv : u ≠ v) :
    (graphOfAssignment τ).Adj u v ↔ τ (edgeVar huv) = true :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩

/-- Canonical Boolean assignment induced by a graph `G : SimpleGraph (Fin n)` and a family of
lexicographic auxiliary bits `aux : LexAuxPair n → Bool`: edge variables record `G.Adj`, triangle
variables record triangles in `G`, and auxiliary variables follow `aux`. -/
noncomputable def assignmentOfGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool := fun _ ↦ false) :
    Fin (totalKSVars n) → Bool := by
  classical
  exact fun idx ↦
    match (ksVarEquiv n).symm idx with
    | .inl (.inl p) => decide (∃ i j : Fin n, p.1 = {i, j} ∧ G.Adj i j)
    | .inl (.inr t) => decide (∀ u ∈ t.1, ∀ v ∈ t.1, u ≠ v → G.Adj u v)
    | .inr a => aux a

/-- Pointwise evaluation of `assignmentOfGraph G aux` at `idx`. -/
theorem assignmentOfGraph_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) (idx : Fin (totalKSVars n)) :
    assignmentOfGraph G aux idx = by
      classical
      exact match (ksVarEquiv n).symm idx with
        | .inl (.inl p) => decide (∃ i j : Fin n, p.1 = {i, j} ∧ G.Adj i j)
        | .inl (.inr t) => decide (∀ u ∈ t.1, ∀ v ∈ t.1, u ≠ v → G.Adj u v)
        | .inr a => aux a := by
  classical
  rfl

/-- Agreement of `assignmentOfGraph G` on edge and triangle variables regardless of `aux`. -/
theorem assignmentOfGraph_apply_inl {n : ℕ} (G : SimpleGraph (Fin n))
    (aux₁ aux₂ : LexAuxPair n → Bool) {idx : Fin (totalKSVars n)}
    {x : EdgePair n ⊕ TriTriple n} (h : (ksVarEquiv n).symm idx = .inl x) :
    assignmentOfGraph G aux₁ idx = assignmentOfGraph G aux₂ idx := by
  classical
  simp only [assignmentOfGraph_apply, h]
  rcases x with p | t <;> rfl

/-- Evaluating `assignmentOfGraph G aux` at a lexicographic auxiliary variable returns `aux a`. -/
@[simp]
theorem assignmentOfGraph_apply_inr {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) {idx : Fin (totalKSVars n)} {a : LexAuxPair n}
    (h : (ksVarEquiv n).symm idx = .inr a) :
    assignmentOfGraph G aux idx = aux a := by
  classical
  simp only [assignmentOfGraph_apply, h]

/-- Evaluating `assignmentOfGraph G aux` on `edgeVar hij` gives `decide (G.Adj i j)`. -/
@[simp]
theorem assignmentOfGraph_edgeVar {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) {i j : Fin n} (hij : i ≠ j) :
    assignmentOfGraph G aux (edgeVar hij) =
      by classical exact decide (G.Adj i j) := by
  classical
  simp only [assignmentOfGraph, edgeVar, Equiv.symm_apply_apply, mkEdgePair, decide_eq_decide]
  constructor
  · rintro ⟨a, b, hp, hab⟩
    have hmem1 : a ∈ ({i, j} : Finset (Fin n)) := by
      rw [hp]; simp [Finset.mem_insert]
    have hmem2 : b ∈ ({i, j} : Finset (Fin n)) := by
      rw [hp]; simp [Finset.mem_insert]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · exact absurd hab (G.loopless.irrefl _)
    · exact hab
    · exact hab.symm
    · exact absurd hab (G.loopless.irrefl _)
  · intro h
    exact ⟨i, j, rfl, h⟩

/-- Evaluating `assignmentOfGraph G aux` on `triVar` gives `true` iff `{i, j, k}` forms a
triangle in `G`. -/
@[simp]
theorem assignmentOfGraph_triVar {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    assignmentOfGraph G aux (triVar hij hik hjk) =
      by classical exact decide (G.Adj i j ∧ G.Adj i k ∧ G.Adj j k) := by
  classical
  simp only [assignmentOfGraph, triVar, Equiv.symm_apply_apply, mkTriTriple]
  rw [decide_eq_decide]
  constructor
  · intro h
    refine ⟨h i (by simp) j (by simp) hij, h i (by simp) k (by simp) hik,
      h j (by simp) k (by simp) hjk⟩
  · rintro ⟨h1, h2, h3⟩ u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm

/-- Evaluating `assignmentOfGraph G aux` on `lexAuxVar hij r` returns `aux (mkEdgePair hij, r)`.
-/
theorem assignmentOfGraph_lexAuxVar {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    assignmentOfGraph G aux (lexAuxVar hij r) = aux (mkEdgePair hij, r) := by
  simp only [assignmentOfGraph, lexAuxVar, Equiv.symm_apply_apply]

/-- Extracting the graph from `assignmentOfGraph G aux` recovers `G` exactly. -/
@[simp]
theorem graphOfAssignment_assignmentOfGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) :
    graphOfAssignment (assignmentOfGraph G aux) = G := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [graphOfAssignment_adj _ huv, assignmentOfGraph_edgeVar]
    simp

end SATVariables

/-! ### 4. Vector Assignments (Uijlen–Westerbaan Cross-Product DAGs, Section 6) -/

section VectorAssignments

/-- A **vector assignment** (Uijlen–Westerbaan cross-product schedule) on a simple graph `G` is a
finite set `pairs` of triples `(c, u, v)` such that `u` and `v` are distinct neighbors of `c` in `G`
and the undirected edge pairs `{s(c, u), s(c, v)}` associated to distinct triples in `pairs` are
pairwise disjoint. -/
@[ext]
structure VectorAssignment {V : Type*} (G : SimpleGraph V) where
  /-- The finite set of cross-product triples `(center, firstNeighbor, secondNeighbor)`. -/
  pairs : Finset (V × V × V)
  /-- The first edge `(center, u)` of each triple belongs to `G`. -/
  adj_fst : ∀ t ∈ pairs, G.Adj t.1 t.2.1
  /-- The second edge `(center, v)` of each triple belongs to `G`. -/
  adj_snd : ∀ t ∈ pairs, G.Adj t.1 t.2.2
  /-- The two neighbors `u` and `v` in each triple are distinct. -/
  ne_snd : ∀ t ∈ pairs, t.2.1 ≠ t.2.2
  /-- Distinct triples in `pairs` use disjoint undirected edge pairs `{s(c, u), s(c, v)}`. -/
  disjoint_edges :
    ∀ t₁ ∈ pairs, ∀ t₂ ∈ pairs, t₁ ≠ t₂ →
      Disjoint ({s(t₁.1, t₁.2.1), s(t₁.1, t₁.2.2)} : Set (Sym2 V))
        {s(t₂.1, t₂.2.1), s(t₂.1, t₂.2.2)}

namespace VectorAssignment

/-- The set of undirected graph edges used in some cross-product triple of `C`. -/
def usedEdges {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ t ∈ C.pairs, e = s(t.1, t.2.1) ∨ e = s(t.1, t.2.2)}

/-- Definitional expansion of `VectorAssignment.usedEdges`. -/
theorem usedEdges_def {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) :
    C.usedEdges = {e : Sym2 V | ∃ t ∈ C.pairs, e = s(t.1, t.2.1) ∨ e = s(t.1, t.2.2)} := by rfl

/-- Membership characterization for `VectorAssignment.usedEdges`. -/
@[simp, grind =]
theorem mem_usedEdges_iff {V : Type*} {G : SimpleGraph V} {C : VectorAssignment G}
    {e : Sym2 V} :
    e ∈ C.usedEdges ↔ ∃ t ∈ C.pairs, e = s(t.1, t.2.1) ∨ e = s(t.1, t.2.2) := by
  exact Iff.rfl

/-- The **free vertices** of a vector assignment `C`: vertices not fixed as the center `c` of any
triple `(c, u, v) ∈ C.pairs`. -/
def FreeVertices {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) : Set V :=
  {v : V | ∀ t ∈ C.pairs, t.1 ≠ v}

/-- Definitional expansion of `VectorAssignment.FreeVertices`. -/
theorem freeVertices_def {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) :
    C.FreeVertices = {v : V | ∀ t ∈ C.pairs, t.1 ≠ v} := by rfl

/-- Membership characterization for `VectorAssignment.FreeVertices`. -/
@[simp, grind =]
theorem mem_freeVertices_iff {V : Type*} {G : SimpleGraph V} {C : VectorAssignment G} {v : V} :
    v ∈ C.FreeVertices ↔ ∀ t ∈ C.pairs, t.1 ≠ v := by exact Iff.rfl

/-- A vector assignment `C` is **single-center** if at most one triple in `C.pairs` has any given
vertex `c` as its center. -/
def IsSingleCenter {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) : Prop :=
  ∀ t₁ ∈ C.pairs, ∀ t₂ ∈ C.pairs, t₁.1 = t₂.1 → t₁ = t₂

/-- Definitional expansion of `VectorAssignment.IsSingleCenter`. -/
theorem isSingleCenter_def {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) :
    C.IsSingleCenter = (∀ t₁ ∈ C.pairs, ∀ t₂ ∈ C.pairs, t₁.1 = t₂.1 → t₁ = t₂) := by rfl

/-- Logical characterization of `VectorAssignment.IsSingleCenter`. -/
theorem isSingleCenter_iff {V : Type*} {G : SimpleGraph V} {C : VectorAssignment G} :
    C.IsSingleCenter ↔ ∀ t₁ ∈ C.pairs, ∀ t₂ ∈ C.pairs, t₁.1 = t₂.1 → t₁ = t₂ := by
  exact Iff.rfl

/-- One-step dependency relation `C.DependsOn u c` (`u ≺ c`): `c` is determined from `u` via some
triple `(c, u, v)` or `(c, v, u)` in `C.pairs`. -/
def DependsOn {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) (u c : V) : Prop :=
  ∃ t ∈ C.pairs, t.1 = c ∧ (u = t.2.1 ∨ u = t.2.2)

/-- Definitional expansion of `VectorAssignment.DependsOn`. -/
theorem dependsOn_def {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) (u c : V) :
    C.DependsOn u c = (∃ t ∈ C.pairs, t.1 = c ∧ (u = t.2.1 ∨ u = t.2.2)) := by rfl

/-- Logical characterization of `VectorAssignment.DependsOn`. -/
@[simp, grind =]
theorem dependsOn_iff {V : Type*} {G : SimpleGraph V} {C : VectorAssignment G} {u c : V} :
    C.DependsOn u c ↔ ∃ t ∈ C.pairs, t.1 = c ∧ (u = t.2.1 ∨ u = t.2.2) := by
  exact Iff.rfl

/-- A vector assignment `C` is **well-founded** (acyclic as a cross-product DAG) if its dependency
relation `C.DependsOn` is well-founded. -/
def IsWellFounded {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) : Prop :=
  WellFounded C.DependsOn

/-- Definitional expansion of `VectorAssignment.IsWellFounded`. -/
theorem isWellFounded_def {V : Type*} {G : SimpleGraph V} (C : VectorAssignment G) :
    C.IsWellFounded = WellFounded C.DependsOn := by rfl

/-- Logical characterization of `VectorAssignment.IsWellFounded`. -/
theorem isWellFounded_iff {V : Type*} {G : SimpleGraph V} {C : VectorAssignment G} :
    C.IsWellFounded ↔ WellFounded C.DependsOn := by exact Iff.rfl

/-- The empty vector assignment on `G`, leaving every vertex free. -/
def empty {V : Type*} (G : SimpleGraph V) : VectorAssignment G where
  pairs := ∅
  adj_fst _ ht := absurd ht (Finset.notMem_empty _)
  adj_snd _ ht := absurd ht (Finset.notMem_empty _)
  ne_snd _ ht := absurd ht (Finset.notMem_empty _)
  disjoint_edges _ ht := absurd ht (Finset.notMem_empty _)

/-- The empty vector assignment has no triples. -/
@[simp]
theorem empty_pairs {V : Type*} (G : SimpleGraph V) : (empty G).pairs = ∅ := by rfl

/-- The empty vector assignment uses no edges. -/
@[simp]
theorem usedEdges_empty {V : Type*} (G : SimpleGraph V) : (empty G).usedEdges = ∅ := by
  ext e
  simp

/-- Every vertex is free under the empty vector assignment. -/
@[simp]
theorem freeVertices_empty {V : Type*} (G : SimpleGraph V) :
    (empty G).FreeVertices = Set.univ := by
  ext v
  simp

/-- The empty vector assignment is single-center. -/
theorem isSingleCenter_empty {V : Type*} (G : SimpleGraph V) :
    (empty G).IsSingleCenter := fun _ ht ↦ absurd ht (Finset.notMem_empty _)

/-- The empty vector assignment is well-founded. -/
theorem isWellFounded_empty {V : Type*} (G : SimpleGraph V) :
    (empty G).IsWellFounded :=
  ⟨fun v ↦ Acc.intro v fun _ ⟨_, ht, _⟩ ↦ absurd ht (Finset.notMem_empty _)⟩

end VectorAssignment

end VectorAssignments

end Papers.arxiv_2306_13319
