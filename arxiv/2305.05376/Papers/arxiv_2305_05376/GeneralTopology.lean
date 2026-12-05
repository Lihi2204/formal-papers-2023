module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zanyar A. Ameen, "A note on somewhat fuzzy
   continuity", arXiv:2305.05376 (v1), https://arxiv.org/abs/2305.05376, DOI:
   https://doi.org/10.22105/jfea.2022.356442.1230. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General-Topology Analogues of Somewhat Continuity and Openness (`arXiv:2305.05376v1`)

This module formalizes the general-topology counterpart stated in the concluding remark at the end
of Section 2 of Zanyar A. Ameen, *A note on somewhat fuzzy continuity* (`arXiv:2305.05376v1`),
built on `TopologicalSpace` together with `TopologicalSpace.IsSemiOpen`,
`TopologicalSpace.IsSemiClosed`, `TopologicalSpace.semiInterior`, and
`TopologicalSpace.semiClosure`:

1. **Operator inequalities and somewhat open / semiopen subsets**:
   `GeneralTopology.interior_subset_semiInterior`,
   `GeneralTopology.semiClosure_subset_closure`, `GeneralTopology.IsSomewhatOpen`,
   `GeneralTopology.IsSomewhatSemiopen`, and open-subset characterizations matching Gentry and
   Hoyle (1971).
2. **Closure characterization, non-empty interior, and equivalence of somewhat openness**:
   `GeneralTopology.isSemiOpen_iff_closure_eq`,
   `GeneralTopology.interior_nonempty_of_isSemiOpen`,
   `GeneralTopology.isSomewhatOpen_iff_isSomewhatSemiopen`, and
   `GeneralTopology.interior_nonempty_iff_semiInterior_nonempty`.
3. **Generalized continuity and openness equivalences**:
   `GeneralTopology.IsSemicontinuous`, `GeneralTopology.IsSomewhatContinuous`,
   `GeneralTopology.IsSomewhatSemicontinuous`, `GeneralTopology.IsSemiopenMap`,
   `GeneralTopology.IsSomewhatOpenMap`, `GeneralTopology.IsSomewhatSemiopenMap`, diagram
   implications, and the main equivalences
   `GeneralTopology.isSomewhatContinuous_iff_isSomewhatSemicontinuous` and
   `GeneralTopology.isSomewhatOpenMap_iff_isSomewhatSemiopenMap`.
4. **Euclidean separation witnesses on `ℝ`**:
   `GeneralTopology.ico_zero_one_isSemiOpen_not_isOpen` and
   `GeneralTopology.ico_union_singleton_isSomewhatOpen_not_isSemiOpen`.

## Main declarations

- `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatOpen`,
  `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatSemiopen`: somewhat open and somewhat
  semiopen subsets of a topological space.
- `Papers.arxiv_2305_05376.GeneralTopology.IsSemicontinuous`,
  `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatContinuous`,
  `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatSemicontinuous`: semicontinuous, somewhat
  continuous, and somewhat semicontinuous maps.
- `Papers.arxiv_2305_05376.GeneralTopology.IsSemiopenMap`,
  `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatOpenMap`,
  `Papers.arxiv_2305_05376.GeneralTopology.IsSomewhatSemiopenMap`: semiopen, somewhat open, and
  somewhat semiopen maps.
- `Papers.arxiv_2305_05376.GeneralTopology.isSemiOpen_iff_closure_eq`,
  `Papers.arxiv_2305_05376.GeneralTopology.interior_nonempty_of_isSemiOpen`,
  `Papers.arxiv_2305_05376.GeneralTopology.isSomewhatOpen_iff_isSomewhatSemiopen`,
  `Papers.arxiv_2305_05376.GeneralTopology.isSomewhatContinuous_iff_isSomewhatSemicontinuous`,
  `Papers.arxiv_2305_05376.GeneralTopology.isSomewhatOpenMap_iff_isSomewhatSemiopenMap`:
  general-topology counterparts of the main lemmas and equivalences.
- `Papers.arxiv_2305_05376.GeneralTopology.ico_zero_one_isSemiOpen_not_isOpen`,
  `Papers.arxiv_2305_05376.GeneralTopology.ico_union_singleton_isSomewhatOpen_not_isSemiOpen`:
  Euclidean separation witnesses on `ℝ`.

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Section 2 concluding remark on general topology (line 240, citing Gentry and Hoyle, 1971):
  `GeneralTopology.IsSomewhatOpen`, `GeneralTopology.IsSomewhatSemiopen`,
  `GeneralTopology.IsSemicontinuous`, `GeneralTopology.IsSomewhatContinuous`,
  `GeneralTopology.IsSomewhatSemicontinuous`, `GeneralTopology.IsSemiopenMap`,
  `GeneralTopology.IsSomewhatOpenMap`, `GeneralTopology.IsSomewhatSemiopenMap`,
  `GeneralTopology.interior_subset_semiInterior`,
  `GeneralTopology.semiClosure_subset_closure`,
  `GeneralTopology.isSemiOpen_iff_closure_eq`,
  `GeneralTopology.interior_nonempty_of_isSemiOpen`,
  `GeneralTopology.isSomewhatOpen_iff_isSomewhatSemiopen`,
  `GeneralTopology.isSomewhatContinuous_iff_isSomewhatSemicontinuous`,
  `GeneralTopology.isSomewhatOpenMap_iff_isSomewhatSemiopenMap`.
-/

public section

namespace Papers.arxiv_2305_05376

namespace GeneralTopology

open Set TopologicalSpace

section SetsAndOperators

variable {X : Type*} [TopologicalSpace X]

/-- In any topological space, the interior of a subset is contained in its semi-interior. -/
theorem interior_subset_semiInterior (s : Set X) : interior s ⊆ semiInterior s :=
  semiInterior_maximal interior_subset isOpen_interior.isSemiOpen

/-- In any topological space, the semi-closure of a subset is contained in its closure. -/
theorem semiClosure_subset_closure (s : Set X) : semiClosure s ⊆ closure s :=
  semiClosure_minimal subset_closure isClosed_closure.isSemiClosed

private lemma semiInterior_empty : semiInterior (∅ : Set X) = ∅ :=
  Subset.antisymm semiInterior_subset (empty_subset _)

/-- A subset `s` of a topological space is somewhat open if `s = ∅` or `interior s` is nonempty. -/
def IsSomewhatOpen (s : Set X) : Prop :=
  s = ∅ ∨ (interior s).Nonempty

/-- Definitional unfolding of `GeneralTopology.IsSomewhatOpen`. -/
lemma isSomewhatOpen_def (s : Set X) :
    IsSomewhatOpen s = (s = ∅ ∨ (interior s).Nonempty) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatOpen`. -/
@[simp, grind =]
lemma isSomewhatOpen_iff {s : Set X} :
    IsSomewhatOpen s ↔ s = ∅ ∨ (interior s).Nonempty := Iff.rfl

/-- Characterization of `GeneralTopology.IsSomewhatOpen` via nonempty open subsets: `s` is somewhat
open iff whenever `s` is nonempty, `s` contains a nonempty open subset. -/
lemma isSomewhatOpen_iff_exists_open {s : Set X} :
    IsSomewhatOpen s ↔ (s.Nonempty → ∃ u : Set X, IsOpen u ∧ u.Nonempty ∧ u ⊆ s) := by
  rw [isSomewhatOpen_iff, or_iff_not_imp_left, ← ne_eq, ← nonempty_iff_ne_empty]
  refine imp_congr_right fun _ ↦ ?_
  constructor
  · intro hint
    exact ⟨interior s, isOpen_interior, hint, interior_subset⟩
  · rintro ⟨u, huo, hune, hus⟩
    exact hune.mono (interior_maximal hus huo)

/-- A subset `s` of a topological space is somewhat semiopen if `s = ∅` or `semiInterior s` is
nonempty. -/
def IsSomewhatSemiopen (s : Set X) : Prop :=
  s = ∅ ∨ (semiInterior s).Nonempty

/-- Definitional unfolding of `GeneralTopology.IsSomewhatSemiopen`. -/
lemma isSomewhatSemiopen_def (s : Set X) :
    IsSomewhatSemiopen s = (s = ∅ ∨ (semiInterior s).Nonempty) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatSemiopen`. -/
@[simp, grind =]
lemma isSomewhatSemiopen_iff {s : Set X} :
    IsSomewhatSemiopen s ↔ s = ∅ ∨ (semiInterior s).Nonempty := Iff.rfl

/-- The empty subset of a topological space is somewhat open. -/
lemma isSomewhatOpen_empty : IsSomewhatOpen (∅ : Set X) :=
  Or.inl rfl

/-- The empty subset of a topological space is somewhat semiopen. -/
lemma isSomewhatSemiopen_empty : IsSomewhatSemiopen (∅ : Set X) :=
  Or.inl rfl

/-- A subset `s` of a topological space is semi-open if and only if
`closure s = closure (interior s)`. -/
theorem isSemiOpen_iff_closure_eq (s : Set X) :
    IsSemiOpen s ↔ closure s = closure (interior s) := by
  constructor
  · intro hs
    refine Subset.antisymm ?_ (closure_mono interior_subset)
    exact closure_minimal (isSemiOpen_iff.mp hs) isClosed_closure
  · intro heq
    rw [isSemiOpen_iff, ← heq]
    exact subset_closure

/-- Every nonempty semi-open subset of a topological space has nonempty interior. -/
theorem interior_nonempty_of_isSemiOpen {s : Set X} (hs : s.Nonempty) (hsemi : IsSemiOpen s) :
    (interior s).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hint
  have hcl : closure s = ∅ := by
    rw [(isSemiOpen_iff_closure_eq s).mp hsemi, hint, closure_empty]
  exact hs.ne_empty (eq_empty_of_subset subset_closure hcl)

/-- A subset `s` of a topological space is somewhat open if and only if it is somewhat semiopen. -/
theorem isSomewhatOpen_iff_isSomewhatSemiopen (s : Set X) :
    IsSomewhatOpen s ↔ IsSomewhatSemiopen s := by
  by_cases hs : s = ∅
  · simp [hs]
  · simp only [isSomewhatOpen_iff, isSomewhatSemiopen_iff, hs, false_or]
    constructor
    · exact fun hint ↦ hint.mono (interior_subset_semiInterior s)
    · rintro ⟨x, hx⟩
      rw [semiInterior_def, mem_sUnion] at hx
      rcases hx with ⟨u, ⟨hu_semi, hus⟩, hxu⟩
      exact (interior_nonempty_of_isSemiOpen ⟨x, hxu⟩ hu_semi).mono (interior_mono hus)

/-- For every subset `s` of a topological space, `interior s` is nonempty if and only if
`semiInterior s` is nonempty. -/
theorem interior_nonempty_iff_semiInterior_nonempty (s : Set X) :
    (interior s).Nonempty ↔ (semiInterior s).Nonempty := by
  by_cases hs : s = ∅
  · simp [hs, semiInterior_empty]
  · simpa [isSomewhatOpen_iff, isSomewhatSemiopen_iff, hs] using
      isSomewhatOpen_iff_isSomewhatSemiopen s

/-- Every semi-open subset of a topological space is somewhat open. -/
theorem isSemiOpen_isSomewhatOpen {s : Set X} (hs : IsSemiOpen s) : IsSomewhatOpen s := by
  rw [isSomewhatOpen_iff]
  by_cases hne : s = ∅
  · exact Or.inl hne
  · exact Or.inr (interior_nonempty_of_isSemiOpen (nonempty_iff_ne_empty.mpr hne) hs)

/-- Every open subset of a topological space is somewhat open. -/
theorem isOpen_isSomewhatOpen {s : Set X} (hs : IsOpen s) : IsSomewhatOpen s :=
  isSemiOpen_isSomewhatOpen hs.isSemiOpen

end SetsAndOperators

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` between topological spaces is semicontinuous (Levine) if preimages of open
sets are semi-open. -/
def IsSemicontinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V)

/-- Definitional unfolding of `GeneralTopology.IsSemicontinuous`. -/
lemma isSemicontinuous_def (f : X → Y) :
    IsSemicontinuous f = ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V) := by rfl

/-- Characterization of `GeneralTopology.IsSemicontinuous`. -/
@[simp, grind =]
lemma isSemicontinuous_iff {f : X → Y} :
    IsSemicontinuous f ↔ ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V) := Iff.rfl

/-- A map `f : X → Y` between topological spaces is somewhat continuous (Gentry–Hoyle) if preimages
of open sets are somewhat open. -/
def IsSomewhatContinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsSomewhatOpen (f ⁻¹' V)

/-- Definitional unfolding of `GeneralTopology.IsSomewhatContinuous`. -/
lemma isSomewhatContinuous_def (f : X → Y) :
    IsSomewhatContinuous f = ∀ V : Set Y, IsOpen V → IsSomewhatOpen (f ⁻¹' V) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatContinuous`. -/
@[simp, grind =]
lemma isSomewhatContinuous_iff {f : X → Y} :
    IsSomewhatContinuous f ↔ ∀ V : Set Y, IsOpen V → IsSomewhatOpen (f ⁻¹' V) := Iff.rfl

/-- Equivalence of `GeneralTopology.IsSomewhatContinuous` with Gentry and Hoyle's nonempty open
subset formulation. -/
lemma isSomewhatContinuous_iff_exists_open {f : X → Y} :
    IsSomewhatContinuous f ↔
      ∀ V : Set Y, IsOpen V → (f ⁻¹' V).Nonempty →
        ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ f ⁻¹' V := by
  simp only [isSomewhatContinuous_iff, isSomewhatOpen_iff_exists_open]

/-- A map `f : X → Y` between topological spaces is somewhat semicontinuous if preimages of open
sets are somewhat semiopen. -/
def IsSomewhatSemicontinuous (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsSomewhatSemiopen (f ⁻¹' V)

/-- Definitional unfolding of `GeneralTopology.IsSomewhatSemicontinuous`. -/
lemma isSomewhatSemicontinuous_def (f : X → Y) :
    IsSomewhatSemicontinuous f = ∀ V : Set Y, IsOpen V → IsSomewhatSemiopen (f ⁻¹' V) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatSemicontinuous`. -/
@[simp, grind =]
lemma isSomewhatSemicontinuous_iff {f : X → Y} :
    IsSomewhatSemicontinuous f ↔ ∀ V : Set Y, IsOpen V → IsSomewhatSemiopen (f ⁻¹' V) := Iff.rfl

/-- A map `f : X → Y` between topological spaces is semiopen if images of open sets are
semi-open. -/
def IsSemiopenMap (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → IsSemiOpen (f '' U)

/-- Definitional unfolding of `GeneralTopology.IsSemiopenMap`. -/
lemma isSemiopenMap_def (f : X → Y) :
    IsSemiopenMap f = ∀ U : Set X, IsOpen U → IsSemiOpen (f '' U) := by rfl

/-- Characterization of `GeneralTopology.IsSemiopenMap`. -/
@[simp, grind =]
lemma isSemiopenMap_iff {f : X → Y} :
    IsSemiopenMap f ↔ ∀ U : Set X, IsOpen U → IsSemiOpen (f '' U) := Iff.rfl

/-- A map `f : X → Y` between topological spaces is somewhat open (Gentry–Hoyle) if images of open
sets are somewhat open. -/
def IsSomewhatOpenMap (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → IsSomewhatOpen (f '' U)

/-- Definitional unfolding of `GeneralTopology.IsSomewhatOpenMap`. -/
lemma isSomewhatOpenMap_def (f : X → Y) :
    IsSomewhatOpenMap f = ∀ U : Set X, IsOpen U → IsSomewhatOpen (f '' U) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatOpenMap`. -/
@[simp, grind =]
lemma isSomewhatOpenMap_iff {f : X → Y} :
    IsSomewhatOpenMap f ↔ ∀ U : Set X, IsOpen U → IsSomewhatOpen (f '' U) := Iff.rfl

/-- Equivalence of `GeneralTopology.IsSomewhatOpenMap` with Gentry and Hoyle's formulation on
nonempty open sets. -/
lemma isSomewhatOpenMap_iff_exists_open {f : X → Y} :
    IsSomewhatOpenMap f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ f '' U := by
  simp only [isSomewhatOpenMap_iff, isSomewhatOpen_iff_exists_open, image_nonempty]

/-- A map `f : X → Y` between topological spaces is somewhat semiopen if images of open sets are
somewhat semiopen. -/
def IsSomewhatSemiopenMap (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → IsSomewhatSemiopen (f '' U)

/-- Definitional unfolding of `GeneralTopology.IsSomewhatSemiopenMap`. -/
lemma isSomewhatSemiopenMap_def (f : X → Y) :
    IsSomewhatSemiopenMap f = ∀ U : Set X, IsOpen U → IsSomewhatSemiopen (f '' U) := by rfl

/-- Characterization of `GeneralTopology.IsSomewhatSemiopenMap`. -/
@[simp, grind =]
lemma isSomewhatSemiopenMap_iff {f : X → Y} :
    IsSomewhatSemiopenMap f ↔ ∀ U : Set X, IsOpen U → IsSomewhatSemiopen (f '' U) := Iff.rfl

/-- Every continuous map between topological spaces is semicontinuous. -/
theorem continuous_isSemicontinuous {f : X → Y} (hf : Continuous f) : IsSemicontinuous f :=
  fun _ hV ↦ (hV.preimage hf).isSemiOpen

/-- Every semicontinuous map between topological spaces is somewhat continuous. -/
theorem isSemicontinuous_isSomewhatContinuous {f : X → Y} (hf : IsSemicontinuous f) :
    IsSomewhatContinuous f :=
  fun V hV ↦ isSemiOpen_isSomewhatOpen (hf V hV)

/-- Every continuous map between topological spaces is somewhat continuous. -/
theorem continuous_isSomewhatContinuous {f : X → Y} (hf : Continuous f) :
    IsSomewhatContinuous f :=
  isSemicontinuous_isSomewhatContinuous (continuous_isSemicontinuous hf)

/-- Every open map between topological spaces is semiopen. -/
theorem isOpenMap_isSemiopenMap {f : X → Y} (hf : IsOpenMap f) : IsSemiopenMap f :=
  fun U hU ↦ (hf U hU).isSemiOpen

/-- Every semiopen map between topological spaces is somewhat open. -/
theorem isSemiopenMap_isSomewhatOpenMap {f : X → Y} (hf : IsSemiopenMap f) :
    IsSomewhatOpenMap f :=
  fun U hU ↦ isSemiOpen_isSomewhatOpen (hf U hU)

/-- Every open map between topological spaces is somewhat open. -/
theorem isOpenMap_isSomewhatOpenMap {f : X → Y} (hf : IsOpenMap f) : IsSomewhatOpenMap f :=
  isSemiopenMap_isSomewhatOpenMap (isOpenMap_isSemiopenMap hf)

/-- A map `f : X → Y` between topological spaces is somewhat continuous if and only if it is
somewhat semicontinuous. -/
theorem isSomewhatContinuous_iff_isSomewhatSemicontinuous (f : X → Y) :
    IsSomewhatContinuous f ↔ IsSomewhatSemicontinuous f := by
  simp only [isSomewhatContinuous_iff, isSomewhatSemicontinuous_iff,
    isSomewhatOpen_iff_isSomewhatSemiopen]

/-- A map `f : X → Y` between topological spaces is somewhat open if and only if it is somewhat
semiopen. -/
theorem isSomewhatOpenMap_iff_isSomewhatSemiopenMap (f : X → Y) :
    IsSomewhatOpenMap f ↔ IsSomewhatSemiopenMap f := by
  simp only [isSomewhatOpenMap_iff, isSomewhatSemiopenMap_iff,
    isSomewhatOpen_iff_isSomewhatSemiopen]

end Maps

section EuclideanSeparation

/-- In Euclidean `ℝ`, the half-open interval `[0, 1)` is semi-open without being open. -/
theorem ico_zero_one_isSemiOpen_not_isOpen :
    IsSemiOpen (Ico (0 : ℝ) 1) ∧ ¬ IsOpen (Ico (0 : ℝ) 1) := by
  constructor
  · rw [isSemiOpen_iff]
    have hsub : Ioo (0 : ℝ) 1 ⊆ interior (Ico (0 : ℝ) 1) :=
      interior_maximal Ioo_subset_Ico_self isOpen_Ioo
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (interior (Ico (0 : ℝ) 1)) := by
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact closure_mono hsub
    exact Ico_subset_Icc_self.trans hcl
  · intro hopen
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen 0 (by norm_num)
    have hmem : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [sub_zero, abs_of_neg (by linarith)]
      linarith
    have hico := hball hmem
    linarith [hico.1]

/-- In Euclidean `ℝ`, `[0, 1) ∪ {2}` is somewhat open without being semi-open. -/
theorem ico_union_singleton_isSomewhatOpen_not_isSemiOpen :
    IsSomewhatOpen (Ico (0 : ℝ) 1 ∪ {2}) ∧ ¬ IsSemiOpen (Ico (0 : ℝ) 1 ∪ {2}) := by
  constructor
  · rw [isSomewhatOpen_iff]
    refine Or.inr ⟨1 / 2, ?_⟩
    exact interior_maximal (Ioo_subset_Ico_self.trans subset_union_left) isOpen_Ioo ⟨by norm_num,
      by norm_num⟩
  · rw [isSemiOpen_iff]
    intro hsemi
    have hint : interior (Ico (0 : ℝ) 1 ∪ {2}) ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      rcases interior_subset hx with hico | htwo
      · exact Ico_subset_Icc_self hico
      · rw [mem_singleton_iff] at htwo
        subst htwo
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
        obtain ⟨ε, hε, hball⟩ := hx
        have hmem : (2 : ℝ) + ε / 2 ∈ Metric.ball (2 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith
        rcases hball hmem with h1 | h2
        · linarith [h1.2]
        · rw [mem_singleton_iff] at h2
          linarith
    have hcl : closure (interior (Ico (0 : ℝ) 1 ∪ {2})) ⊆ Icc (0 : ℝ) 1 :=
      closure_minimal hint isClosed_Icc
    have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := hcl (hsemi (Or.inr (mem_singleton 2)))
    linarith [h2.2]

end EuclideanSeparation

end GeneralTopology

end Papers.arxiv_2305_05376
