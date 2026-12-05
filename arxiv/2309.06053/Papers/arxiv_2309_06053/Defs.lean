module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.MSeparation

/-!
# Core Graphical Definitions for Confounder Selection via Iterative Graph Expansion

This module develops the foundational path sets, ancestrally unblocked path classes, refined mixed
connection and setwise separation relations, symmetric adjustment sets, non-ancestral walk blocking,
endpoint-simple mixed walks, bidirected and collider-connected path predicates, and primary and
target-admissible primary adjustment sets for `arXiv:2309.06053` (*Confounder selection via
iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- Path classes and ancestrally unblocked path classes (`Section 3`, `Definitions 1–2`,
  `Remarks 1–2`):
  `allPaths`, `directedPaths`, `confoundingPaths`, `confoundingArcs`, `mConnArcs`, `tailHeadPaths`,
  `anyHeadPaths`, `tailTailPaths`, `multiArcConfoundingPaths`, and their ancestrally unblocked
  counterparts `unblockedAllPaths`, `unblockedDirectedPaths`, `unblockedConfoundingPaths`,
  `unblockedConfoundingArcs`, `unblockedMConnArcs`, `unblockedTailHeadPaths`,
  `unblockedAnyHeadPaths`, `unblockedTailTailPaths`, `unblockedMultiArcConfoundingPaths`.
- Refined connection relations and setwise separations (`Definition 3`, `Appendix C`):
  `HasDirectedConn`, `HasConfArcConn`, `HasConfPathConn`, `HasMConn`, `SetConfArcSep`,
  `SetConfPathSep`.
- Symmetric, sufficient, and minimal sufficient adjustment sets (`Definition 4`):
  `IsAdjustmentSet`, `IsSufficientAdjustmentSet`, `IsMinimalSufficientAdjustmentSet`.
- Non-ancestral walk blocking, endpoint-simple walks, and district/collider connectivity
  (`Section 4`, `Definitions 5–6`): `IsWalkBlocked`, `IsWalkUnblocked`, `IsSimpleWalk`,
  `unblockedWalks`, `unblockedDirectedWalks`, `unblockedConfWalks`, `unblockedConfArcWalks`,
  `unblockedSimpleWalks`, `unblockedSimpleDirectedWalks`, `unblockedSimpleConfWalks`,
  `unblockedSimpleConfArcWalks`, `HasBidirectedPath`, `IsColliderConnected`.
- Primary and target-admissible primary adjustment sets (`Section 5.1`, `Definition 7`):
  `IsPrimaryAdjustmentSet`, `IsMinimalPrimaryAdjustmentSet`, `IsTargetPrimaryAdjustmentSet`,
  `IsMinimalTargetPrimaryAdjustmentSet`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section PathSets
variable {V : Type*}

/-- The set $\mathcal{P}[A \mathrel{\bowtie} B]$ of all positive-length vertex-simple mixed paths
between `A` and `B` in `G`. -/
def allPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath}
lemma allPaths_def (G : DirectedMixedGraph V) (A B : V) :
    allPaths G A B = {p | 0 < p.length ∧ p.IsPath} := by rfl
@[simp, grind =] theorem mem_allPaths_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p ∈ allPaths G A B ↔ 0 < p.length ∧ p.IsPath := by rfl

/-- The set $\mathcal{P}[A \rightsquigarrow B]$ of all positive-length directed paths from `A` to
`B` in `G`. -/
def directedPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.IsDirected}
lemma directedPaths_def (G : DirectedMixedGraph V) (A B : V) :
    directedPaths G A B = {p | 0 < p.length ∧ p.IsPath ∧ p.IsDirected} := by rfl
@[simp, grind =] theorem mem_directedPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ directedPaths G A B ↔ 0 < p.length ∧ p.IsPath ∧ p.IsDirected := by rfl

/-- The set $\mathcal{P}[A \leftrightsquigarrow B]$ of confounding paths between `A` and `B` in
`G`: positive-length paths carrying arrowheads into both endpoints `A` and `B`. -/
def confoundingPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true}
lemma confoundingPaths_def (G : DirectedMixedGraph V) (A B : V) :
    confoundingPaths G A B =
      {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true} := by rfl
@[simp, grind =] theorem mem_confoundingPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ confoundingPaths G A B ↔
      0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true := by rfl

/-- The set of confounding arcs between `A` and `B` in `G`: collider-free confounding paths. -/
def confoundingArcs (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true ∧ p.IsColliderFree}
lemma confoundingArcs_def (G : DirectedMixedGraph V) (A B : V) :
    confoundingArcs G A B =
      {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true ∧
        p.IsColliderFree} := by rfl
@[simp, grind =] theorem mem_confoundingArcs_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ confoundingArcs G A B ↔
      0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧ p.hasTermHead = true ∧
        p.IsColliderFree := by rfl

/-- The set of collider-free mixed paths ($m$-connecting arcs) between `A` and `B` in `G`. -/
def mConnArcs (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree}
lemma mConnArcs_def (G : DirectedMixedGraph V) (A B : V) :
    mConnArcs G A B = {p | 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree} := by rfl
@[simp, grind =] theorem mem_mConnArcs_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p ∈ mConnArcs G A B ↔ 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree := by rfl

/-- Positive-length paths from `A` to `B` starting with a tail at `A` and ending with an arrowhead
into `B`. -/
def tailHeadPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = true}
lemma tailHeadPaths_def (G : DirectedMixedGraph V) (A B : V) :
    tailHeadPaths G A B =
      {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = true} := by rfl
@[simp, grind =] theorem mem_tailHeadPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ tailHeadPaths G A B ↔
      0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = true := by rfl

/-- Positive-length paths from `A` to `B` ending with an arrowhead into `B` regardless of initial
mark at `A`. -/
def anyHeadPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.hasTermHead = true}
lemma anyHeadPaths_def (G : DirectedMixedGraph V) (A B : V) :
    anyHeadPaths G A B = {p | 0 < p.length ∧ p.IsPath ∧ p.hasTermHead = true} := by rfl
@[simp, grind =] theorem mem_anyHeadPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ anyHeadPaths G A B ↔ 0 < p.length ∧ p.IsPath ∧ p.hasTermHead = true := by rfl

/-- Positive-length paths between `A` and `B` carrying tails at both endpoints `A` and `B`. -/
def tailTailPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = false}
lemma tailTailPaths_def (G : DirectedMixedGraph V) (A B : V) :
    tailTailPaths G A B =
      {p | 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = false} := by rfl
@[simp, grind =] theorem mem_tailTailPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ tailTailPaths G A B ↔
      0 < p.length ∧ p.IsPath ∧ p.hasInitHead = false ∧ p.hasTermHead = false := by rfl

/-- Confounding paths between `A` and `B` containing at least one interior collider. -/
def multiArcConfoundingPaths (G : DirectedMixedGraph V) (A B : V) : Set (G.Walk A B) :=
  {p | p ∈ confoundingPaths G A B ∧ p.colliders ≠ []}
lemma multiArcConfoundingPaths_def (G : DirectedMixedGraph V) (A B : V) :
    multiArcConfoundingPaths G A B = {p | p ∈ confoundingPaths G A B ∧ p.colliders ≠ []} := by rfl
@[simp, grind =] theorem mem_multiArcConfoundingPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} :
    p ∈ multiArcConfoundingPaths G A B ↔ p ∈ confoundingPaths G A B ∧ p.colliders ≠ [] := by rfl

/-- Paths in `allPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedAllPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ allPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedAllPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedAllPaths G A B C = {p ∈ allPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedAllPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedAllPaths G A B C ↔ p ∈ allPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Directed paths in `directedPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedDirectedPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ directedPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedDirectedPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedDirectedPaths G A B C =
      {p ∈ directedPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedDirectedPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedDirectedPaths G A B C ↔
      p ∈ directedPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Confounding paths in `confoundingPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedConfoundingPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ confoundingPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedConfoundingPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedConfoundingPaths G A B C =
      {p ∈ confoundingPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedConfoundingPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedConfoundingPaths G A B C ↔
      p ∈ confoundingPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Confounding arcs in `confoundingArcs G A B` that are ancestrally unblocked given `C`. -/
def unblockedConfoundingArcs (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ confoundingArcs G A B | p.IsAncestrallyUnblocked C}
lemma unblockedConfoundingArcs_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedConfoundingArcs G A B C =
      {p ∈ confoundingArcs G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedConfoundingArcs_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedConfoundingArcs G A B C ↔
      p ∈ confoundingArcs G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Collider-free paths in `mConnArcs G A B` that are ancestrally unblocked given `C`. -/
def unblockedMConnArcs (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ mConnArcs G A B | p.IsAncestrallyUnblocked C}
lemma unblockedMConnArcs_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedMConnArcs G A B C = {p ∈ mConnArcs G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedMConnArcs_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedMConnArcs G A B C ↔ p ∈ mConnArcs G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Paths in `tailHeadPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedTailHeadPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ tailHeadPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedTailHeadPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedTailHeadPaths G A B C =
      {p ∈ tailHeadPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedTailHeadPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedTailHeadPaths G A B C ↔
      p ∈ tailHeadPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Paths in `anyHeadPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedAnyHeadPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ anyHeadPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedAnyHeadPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedAnyHeadPaths G A B C = {p ∈ anyHeadPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedAnyHeadPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedAnyHeadPaths G A B C ↔ p ∈ anyHeadPaths G A B ∧ p.IsAncestrallyUnblocked C := by
  rfl

/-- Paths in `tailTailPaths G A B` that are ancestrally unblocked given `C`. -/
def unblockedTailTailPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {p ∈ tailTailPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedTailTailPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedTailTailPaths G A B C =
      {p ∈ tailTailPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedTailTailPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedTailTailPaths G A B C ↔
      p ∈ tailTailPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-- Multi-collider confounding paths in `multiArcConfoundingPaths G A B` that are ancestrally
unblocked given `C`. -/
def unblockedMultiArcConfoundingPaths (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    Set (G.Walk A B) :=
  {p ∈ multiArcConfoundingPaths G A B | p.IsAncestrallyUnblocked C}
lemma unblockedMultiArcConfoundingPaths_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedMultiArcConfoundingPaths G A B C =
      {p ∈ multiArcConfoundingPaths G A B | p.IsAncestrallyUnblocked C} := by rfl
@[simp, grind =] theorem mem_unblockedMultiArcConfoundingPaths_iff {G : DirectedMixedGraph V}
    {A B : V} {C : Set V} {p : G.Walk A B} :
    p ∈ unblockedMultiArcConfoundingPaths G A B C ↔
      p ∈ multiArcConfoundingPaths G A B ∧ p.IsAncestrallyUnblocked C := by rfl

/-! ### Basic path-set inclusions, self-emptiness, and reversal symmetry -/

private lemma directed_hasInitHead_and_hasTermHead {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} (hl : 0 < p.length) (hp : p.IsDirected) :
    p.hasInitHead = false ∧ p.hasTermHead = true := by
  induction p with
  | nil => simp at hl
  | cons s q ih =>
    obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hp
    refine ⟨by rw [Walk.hasInitHead_cons]; exact s.hasInitHead_eq_false_iff.mpr hs, ?_⟩
    cases q with
    | nil => rw [Walk.hasTermHead_cons_nil]; exact hs.hasTermHead
    | cons s₂ r => rw [Walk.hasTermHead_cons_cons]; exact (ih (by simp) hq).2

theorem directedPaths_subset_allPaths (G : DirectedMixedGraph V) (A B : V) :
    directedPaths G A B ⊆ allPaths G A B := by rintro p ⟨hl, hp, _⟩; exact ⟨hl, hp⟩
theorem confoundingPaths_subset_allPaths (G : DirectedMixedGraph V) (A B : V) :
    confoundingPaths G A B ⊆ allPaths G A B := by rintro p ⟨hl, hp, _, _⟩; exact ⟨hl, hp⟩
theorem confoundingArcs_subset_confoundingPaths (G : DirectedMixedGraph V) (A B : V) :
    confoundingArcs G A B ⊆ confoundingPaths G A B := by
  rintro p ⟨hl, hp, hi, ht, _⟩; exact ⟨hl, hp, hi, ht⟩
theorem confoundingArcs_subset_mConnArcs (G : DirectedMixedGraph V) (A B : V) :
    confoundingArcs G A B ⊆ mConnArcs G A B := by rintro p ⟨hl, hp, _, _, hcf⟩; exact ⟨hl, hp, hcf⟩
theorem mConnArcs_subset_allPaths (G : DirectedMixedGraph V) (A B : V) :
    mConnArcs G A B ⊆ allPaths G A B := by rintro p ⟨hl, hp, _⟩; exact ⟨hl, hp⟩
theorem directedPaths_subset_mConnArcs (G : DirectedMixedGraph V) (A B : V) :
    directedPaths G A B ⊆ mConnArcs G A B := by
  rintro p ⟨hl, hp, hdir⟩; exact ⟨hl, hp, hdir.isColliderFree⟩
theorem directedPaths_subset_tailHeadPaths (G : DirectedMixedGraph V) (A B : V) :
    directedPaths G A B ⊆ tailHeadPaths G A B := by
  rintro p ⟨hl, hp, hdir⟩
  obtain ⟨hi, ht⟩ := directed_hasInitHead_and_hasTermHead hl hdir
  exact ⟨hl, hp, hi, ht⟩
theorem tailHeadPaths_subset_anyHeadPaths (G : DirectedMixedGraph V) (A B : V) :
    tailHeadPaths G A B ⊆ anyHeadPaths G A B := by rintro p ⟨hl, hp, _, ht⟩; exact ⟨hl, hp, ht⟩
theorem confoundingPaths_subset_anyHeadPaths (G : DirectedMixedGraph V) (A B : V) :
    confoundingPaths G A B ⊆ anyHeadPaths G A B := by rintro p ⟨hl, hp, _, ht⟩; exact ⟨hl, hp, ht⟩
theorem multiArcConfoundingPaths_subset_confoundingPaths (G : DirectedMixedGraph V) (A B : V) :
    multiArcConfoundingPaths G A B ⊆ confoundingPaths G A B := by rintro p ⟨hp, _⟩; exact hp

theorem unblockedDirectedPaths_subset_unblockedAllPaths (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedDirectedPaths G A B C ⊆ unblockedAllPaths G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨directedPaths_subset_allPaths G A B hp, hu⟩
theorem unblockedConfoundingPaths_subset_unblockedAllPaths (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedConfoundingPaths G A B C ⊆ unblockedAllPaths G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨confoundingPaths_subset_allPaths G A B hp, hu⟩
theorem unblockedConfoundingArcs_subset_unblockedConfoundingPaths (G : DirectedMixedGraph V)
    (A B : V) (C : Set V) :
    unblockedConfoundingArcs G A B C ⊆ unblockedConfoundingPaths G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨confoundingArcs_subset_confoundingPaths G A B hp, hu⟩
theorem unblockedConfoundingArcs_subset_unblockedMConnArcs (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedConfoundingArcs G A B C ⊆ unblockedMConnArcs G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨confoundingArcs_subset_mConnArcs G A B hp, hu⟩
theorem unblockedMConnArcs_subset_unblockedAllPaths (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedMConnArcs G A B C ⊆ unblockedAllPaths G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨mConnArcs_subset_allPaths G A B hp, hu⟩
theorem unblockedTailHeadPaths_subset_unblockedAnyHeadPaths (G : DirectedMixedGraph V) (A B : V)
    (C : Set V) : unblockedTailHeadPaths G A B C ⊆ unblockedAnyHeadPaths G A B C := by
  rintro p ⟨hp, hu⟩; exact ⟨tailHeadPaths_subset_anyHeadPaths G A B hp, hu⟩

@[simp] theorem allPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V) :
    allPaths G A A = ∅ := by
  ext p
  simp only [mem_allPaths_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hl hp ↦ hp.ne_of_length_pos hl rfl
@[simp] theorem directedPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V) :
    directedPaths G A A = ∅ := by
  rw [← subset_empty_iff, ← allPaths_self_eq_empty G A]; exact directedPaths_subset_allPaths G A A
@[simp] theorem confoundingPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V) :
    confoundingPaths G A A = ∅ := by
  rw [← subset_empty_iff, ← allPaths_self_eq_empty G A]
  exact confoundingPaths_subset_allPaths G A A
@[simp] theorem confoundingArcs_self_eq_empty (G : DirectedMixedGraph V) (A : V) :
    confoundingArcs G A A = ∅ := by
  rw [← subset_empty_iff, ← confoundingPaths_self_eq_empty G A]
  exact confoundingArcs_subset_confoundingPaths G A A
@[simp] theorem mConnArcs_self_eq_empty (G : DirectedMixedGraph V) (A : V) :
    mConnArcs G A A = ∅ := by
  rw [← subset_empty_iff, ← allPaths_self_eq_empty G A]; exact mConnArcs_subset_allPaths G A A
@[simp] theorem unblockedAllPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    unblockedAllPaths G A A C = ∅ := by ext p; simp [allPaths_self_eq_empty]
@[simp] theorem unblockedDirectedPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V)
    (C : Set V) : unblockedDirectedPaths G A A C = ∅ := by ext p; simp [directedPaths_self_eq_empty]
@[simp] theorem unblockedConfoundingPaths_self_eq_empty (G : DirectedMixedGraph V) (A : V)
    (C : Set V) : unblockedConfoundingPaths G A A C = ∅ := by
  ext p; simp [confoundingPaths_self_eq_empty]
@[simp] theorem unblockedConfoundingArcs_self_eq_empty (G : DirectedMixedGraph V) (A : V)
    (C : Set V) : unblockedConfoundingArcs G A A C = ∅ := by
  ext p; simp [confoundingArcs_self_eq_empty]
@[simp] theorem unblockedMConnArcs_self_eq_empty (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    unblockedMConnArcs G A A C = ∅ := by ext p; simp [mConnArcs_self_eq_empty]

theorem reverse_mem_allPaths_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p.reverse ∈ allPaths G B A ↔ p ∈ allPaths G A B := by simp
theorem reverse_mem_confoundingPaths_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p.reverse ∈ confoundingPaths G B A ↔ p ∈ confoundingPaths G A B := by
  simp only [mem_confoundingPaths_iff, Walk.length_reverse, Walk.isPath_reverse_iff,
    Walk.hasInitHead_reverse, Walk.hasTermHead_reverse]; tauto
theorem reverse_mem_confoundingArcs_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p.reverse ∈ confoundingArcs G B A ↔ p ∈ confoundingArcs G A B := by
  simp only [mem_confoundingArcs_iff, Walk.length_reverse, Walk.isPath_reverse_iff,
    Walk.hasInitHead_reverse, Walk.hasTermHead_reverse, Walk.isColliderFree_reverse_iff]; tauto
theorem reverse_mem_mConnArcs_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p.reverse ∈ mConnArcs G B A ↔ p ∈ mConnArcs G A B := by simp
theorem reverse_mem_tailTailPaths_iff {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B} :
    p.reverse ∈ tailTailPaths G B A ↔ p ∈ tailTailPaths G A B := by
  simp only [mem_tailTailPaths_iff, Walk.length_reverse, Walk.isPath_reverse_iff,
    Walk.hasInitHead_reverse, Walk.hasTermHead_reverse]; tauto
theorem reverse_mem_unblockedAllPaths_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    {p : G.Walk A B} :
    p.reverse ∈ unblockedAllPaths G B A C ↔ p ∈ unblockedAllPaths G A B C := by simp
theorem reverse_mem_unblockedConfoundingPaths_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p.reverse ∈ unblockedConfoundingPaths G B A C ↔ p ∈ unblockedConfoundingPaths G A B C := by
  simp only [mem_unblockedConfoundingPaths_iff, reverse_mem_confoundingPaths_iff,
    Walk.isAncestrallyUnblocked_reverse_iff]
theorem reverse_mem_unblockedConfoundingArcs_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {p : G.Walk A B} :
    p.reverse ∈ unblockedConfoundingArcs G B A C ↔ p ∈ unblockedConfoundingArcs G A B C := by
  simp only [mem_unblockedConfoundingArcs_iff, reverse_mem_confoundingArcs_iff,
    Walk.isAncestrallyUnblocked_reverse_iff]

theorem nonempty_allPaths_comm {G : DirectedMixedGraph V} {A B : V} :
    (allPaths G A B).Nonempty ↔ (allPaths G B A).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_allPaths_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_allPaths_iff.mpr hp⟩⟩
theorem nonempty_confoundingPaths_comm {G : DirectedMixedGraph V} {A B : V} :
    (confoundingPaths G A B).Nonempty ↔ (confoundingPaths G B A).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_confoundingPaths_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_confoundingPaths_iff.mpr hp⟩⟩
theorem nonempty_confoundingArcs_comm {G : DirectedMixedGraph V} {A B : V} :
    (confoundingArcs G A B).Nonempty ↔ (confoundingArcs G B A).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_confoundingArcs_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_confoundingArcs_iff.mpr hp⟩⟩
theorem nonempty_unblockedAllPaths_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    (unblockedAllPaths G A B C).Nonempty ↔ (unblockedAllPaths G B A C).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedAllPaths_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedAllPaths_iff.mpr hp⟩⟩
theorem nonempty_unblockedConfoundingPaths_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    (unblockedConfoundingPaths G A B C).Nonempty ↔
      (unblockedConfoundingPaths G B A C).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedConfoundingPaths_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedConfoundingPaths_iff.mpr hp⟩⟩
theorem nonempty_unblockedConfoundingArcs_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    (unblockedConfoundingArcs G A B C).Nonempty ↔
      (unblockedConfoundingArcs G B A C).Nonempty := by
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedConfoundingArcs_iff.mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, reverse_mem_unblockedConfoundingArcs_iff.mpr hp⟩⟩

end PathSets

section ConnectionRelations
variable {V : Type*}

/-- Directed connection $A \rightsquigarrow B \mid C$ in `G`: existence of an ancestrally unblocked
directed path from `A` to `B` given `C`. -/
def HasDirectedConn (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Prop :=
  (unblockedDirectedPaths G A B C).Nonempty
lemma hasDirectedConn_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    HasDirectedConn G A B C = (unblockedDirectedPaths G A B C).Nonempty := by rfl
@[simp, grind =] theorem hasDirectedConn_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasDirectedConn G A B C ↔ (unblockedDirectedPaths G A B C).Nonempty := by rfl

/-- Confounding-arc connection between `A` and `B` given `C` in `G`: existence of an ancestrally
unblocked confounding arc between `A` and `B` given `C`. -/
def HasConfArcConn (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Prop :=
  (unblockedConfoundingArcs G A B C).Nonempty
lemma hasConfArcConn_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    HasConfArcConn G A B C = (unblockedConfoundingArcs G A B C).Nonempty := by rfl
@[simp, grind =] theorem hasConfArcConn_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasConfArcConn G A B C ↔ (unblockedConfoundingArcs G A B C).Nonempty := by rfl

/-- Confounding-path connection $A \leftrightsquigarrow B \mid C$ in `G`: existence of an
ancestrally unblocked confounding path between `A` and `B` given `C`. -/
def HasConfPathConn (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Prop :=
  (unblockedConfoundingPaths G A B C).Nonempty
lemma hasConfPathConn_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    HasConfPathConn G A B C = (unblockedConfoundingPaths G A B C).Nonempty := by rfl
@[simp, grind =] theorem hasConfPathConn_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasConfPathConn G A B C ↔ (unblockedConfoundingPaths G A B C).Nonempty := by rfl

/-- Pairwise $m$-connection $A \mathrel{\bowtie} B \mid C$ in `G` via `unblockedAllPaths`. -/
def HasMConn (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Prop :=
  (unblockedAllPaths G A B C).Nonempty
lemma hasMConn_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    HasMConn G A B C = (unblockedAllPaths G A B C).Nonempty := by rfl
@[simp, grind =] theorem hasMConn_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasMConn G A B C ↔ (unblockedAllPaths G A B C).Nonempty := by rfl

/-- `HasMConn G A B C` coincides unconditionally with `G.MConnected A B C`. -/
theorem hasMConn_iff_mConnected {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasMConn G A B C ↔ G.MConnected A B C := by
  simp only [hasMConn_iff, Set.Nonempty, mem_unblockedAllPaths_iff, mem_allPaths_iff,
    mConnected_iff, and_assoc]

theorem HasConfArcConn.symm {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfArcConn G A B C) : HasConfArcConn G B A C := by
  exact nonempty_unblockedConfoundingArcs_comm.mp h
theorem hasConfArcConn_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasConfArcConn G A B C ↔ HasConfArcConn G B A C := by
  exact nonempty_unblockedConfoundingArcs_comm
theorem HasConfPathConn.symm {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfPathConn G A B C) : HasConfPathConn G B A C := by
  exact nonempty_unblockedConfoundingPaths_comm.mp h
theorem hasConfPathConn_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasConfPathConn G A B C ↔ HasConfPathConn G B A C := by
  exact nonempty_unblockedConfoundingPaths_comm
theorem HasMConn.symm {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasMConn G A B C) : HasMConn G B A C := by exact nonempty_unblockedAllPaths_comm.mp h
theorem hasMConn_comm {G : DirectedMixedGraph V} {A B : V} {C : Set V} :
    HasMConn G A B C ↔ HasMConn G B A C := by exact nonempty_unblockedAllPaths_comm

theorem HasConfArcConn.to_hasConfPathConn {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfArcConn G A B C) : HasConfPathConn G A B C := by
  exact h.mono (unblockedConfoundingArcs_subset_unblockedConfoundingPaths G A B C)
theorem HasConfPathConn.to_hasMConn {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfPathConn G A B C) : HasMConn G A B C := by
  exact h.mono (unblockedConfoundingPaths_subset_unblockedAllPaths G A B C)
theorem HasDirectedConn.to_hasMConn {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasDirectedConn G A B C) : HasMConn G A B C := by
  exact h.mono (unblockedDirectedPaths_subset_unblockedAllPaths G A B C)

theorem HasMConn.ne {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasMConn G A B C) : A ≠ B := by exact (hasMConn_iff_mConnected.mp h).ne
theorem HasDirectedConn.ne {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasDirectedConn G A B C) : A ≠ B := by exact h.to_hasMConn.ne
theorem HasConfArcConn.ne {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfArcConn G A B C) : A ≠ B := by exact h.to_hasConfPathConn.to_hasMConn.ne
theorem HasConfPathConn.ne {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasConfPathConn G A B C) : A ≠ B := by exact h.to_hasMConn.ne

theorem not_hasDirectedConn_self (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    ¬ HasDirectedConn G A A C := by simp
theorem not_hasConfArcConn_self (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    ¬ HasConfArcConn G A A C := by simp
theorem not_hasConfPathConn_self (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    ¬ HasConfPathConn G A A C := by simp
theorem not_hasMConn_self (G : DirectedMixedGraph V) (A : V) (C : Set V) :
    ¬ HasMConn G A A C := by simp

theorem HasDirectedConn.mem_strictDescendants {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    (h : HasDirectedConn G A B C) : B ∈ G.strictDescendants A := by
  obtain ⟨p, ⟨hl, _, hdir⟩, _⟩ := h
  exact mem_strictDescendants_iff.mpr (hdir.transGen hl)

/-- On an ADMG `G`, `HasDirectedConn G A B ∅` holds iff `B ∈ G.strictDescendants A`. -/
theorem hasDirectedConn_empty_iff_mem_strictDescendants {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} :
    HasDirectedConn G A B ∅ ↔ B ∈ G.strictDescendants A := by
  refine ⟨HasDirectedConn.mem_strictDescendants, fun hB ↦ ?_⟩
  obtain ⟨p, hl, hdir⟩ := Walk.exists_isDirected_of_transGen (mem_strictDescendants_iff.mp hB)
  refine ⟨p, ⟨hl, hG.isPath_of_isDirected hdir, hdir⟩, ?_⟩
  rw [Walk.isAncestrallyUnblocked_iff, Walk.isColliderFree_iff.mp hdir.isColliderFree]
  simp

/-- Setwise confounding-arc separation between vertex sets `A` and `B` given `C` in `G`. -/
def SetConfArcSep (G : DirectedMixedGraph V) (A B C : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfArcConn G a b C
lemma setConfArcSep_def (G : DirectedMixedGraph V) (A B C : Set V) :
    SetConfArcSep G A B C = ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfArcConn G a b C := by rfl
@[simp, grind =] theorem setConfArcSep_iff {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfArcSep G A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfArcConn G a b C := by rfl

theorem SetConfArcSep.symm {G : DirectedMixedGraph V} {A B C : Set V}
    (h : SetConfArcSep G A B C) : SetConfArcSep G B A C := by
  intro b hb a ha hab; exact h a ha b hb hab.symm
theorem setConfArcSep_comm {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfArcSep G A B C ↔ SetConfArcSep G B A C := by
  exact ⟨SetConfArcSep.symm, SetConfArcSep.symm⟩

/-- Setwise confounding-path separation between vertex sets `A` and `B` given `C` in `G`. -/
def SetConfPathSep (G : DirectedMixedGraph V) (A B C : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfPathConn G a b C
lemma setConfPathSep_def (G : DirectedMixedGraph V) (A B C : Set V) :
    SetConfPathSep G A B C = ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfPathConn G a b C := by rfl
@[simp, grind =] theorem setConfPathSep_iff {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfPathSep G A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ HasConfPathConn G a b C := by rfl

theorem SetConfPathSep.symm {G : DirectedMixedGraph V} {A B C : Set V}
    (h : SetConfPathSep G A B C) : SetConfPathSep G B A C := by
  intro b hb a ha hab; exact h a ha b hb hab.symm
theorem setConfPathSep_comm {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfPathSep G A B C ↔ SetConfPathSep G B A C := by
  exact ⟨SetConfPathSep.symm, SetConfPathSep.symm⟩
theorem SetConfPathSep.to_setConfArcSep {G : DirectedMixedGraph V} {A B C : Set V}
    (h : SetConfPathSep G A B C) : SetConfArcSep G A B C := by
  intro a ha b hb hab; exact h a ha b hb hab.to_hasConfPathConn

end ConnectionRelations

section AdjustmentSets
variable {V : Type*}

/-- Symmetric adjustment set `S` for `X` and `Y` in `G`: `S` avoids `{X, Y}` and contains no strict
descendants of `X` or `Y`. -/
def IsAdjustmentSet (G : DirectedMixedGraph V) (X Y : V) (S : Set V) : Prop :=
  S ⊆ ({X, Y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants X) ∧ Disjoint S (G.strictDescendants Y)
lemma isAdjustmentSet_def (G : DirectedMixedGraph V) (X Y : V) (S : Set V) :
    IsAdjustmentSet G X Y S =
      (S ⊆ ({X, Y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants X) ∧
        Disjoint S (G.strictDescendants Y)) := by rfl
@[simp, grind =] theorem isAdjustmentSet_iff {G : DirectedMixedGraph V} {X Y : V} {S : Set V} :
    IsAdjustmentSet G X Y S ↔
      S ⊆ ({X, Y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants X) ∧
        Disjoint S (G.strictDescendants Y) := by rfl

theorem IsAdjustmentSet.symm {G : DirectedMixedGraph V} {X Y : V} {S : Set V}
    (h : IsAdjustmentSet G X Y S) : IsAdjustmentSet G Y X S := by
  rcases h with ⟨hsub, hdX, hdY⟩; rw [pair_comm] at hsub; exact ⟨hsub, hdY, hdX⟩
theorem isAdjustmentSet_comm {G : DirectedMixedGraph V} {X Y : V} {S : Set V} :
    IsAdjustmentSet G X Y S ↔ IsAdjustmentSet G Y X S := by
  exact ⟨IsAdjustmentSet.symm, IsAdjustmentSet.symm⟩
theorem IsAdjustmentSet.mono {G : DirectedMixedGraph V} {X Y : V} {S S' : Set V} (hsub : S' ⊆ S)
    (h : IsAdjustmentSet G X Y S) : IsAdjustmentSet G X Y S' := by
  exact ⟨hsub.trans h.1, h.2.1.mono_left hsub, h.2.2.mono_left hsub⟩
theorem IsAdjustmentSet.notMem_left {G : DirectedMixedGraph V} {X Y : V} {S : Set V}
    (h : IsAdjustmentSet G X Y S) : X ∉ S := by intro hX; exact h.1 hX (by simp)
theorem IsAdjustmentSet.notMem_right {G : DirectedMixedGraph V} {X Y : V} {S : Set V}
    (h : IsAdjustmentSet G X Y S) : Y ∉ S := by intro hY; exact h.1 hY (by simp)
theorem isAdjustmentSet_empty (G : DirectedMixedGraph V) (X Y : V) :
    IsAdjustmentSet G X Y ∅ := by simp

/-- On an ADMG `G`, `IsAdjustmentSet G X Y S` holds iff `S` avoids `{X, Y}` and no vertex in `S` is
reachable by a directed path from `X` or `Y`. -/
theorem isAdjustmentSet_iff_not_hasDirectedConn {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} {S : Set V} :
    IsAdjustmentSet G X Y S ↔
      S ⊆ ({X, Y} : Set V)ᶜ ∧
        ∀ z ∈ S, ¬ HasDirectedConn G X z ∅ ∧ ¬ HasDirectedConn G Y z ∅ := by
  rw [isAdjustmentSet_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [disjoint_left, ← hasDirectedConn_empty_iff_mem_strictDescendants hG, forall_and]

/-- On an ADMG `G`, for `S ⊆ ({X, Y} : Set V)ᶜ`, `IsAdjustmentSet G X Y S` holds iff no vertex in
`S` is reachable by a directed path from `X` or `Y`. -/
theorem isAdjustmentSet_of_subset_compl_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V}
    {S : Set V} (hS : S ⊆ ({X, Y} : Set V)ᶜ) :
    IsAdjustmentSet G X Y S ↔
      ∀ z ∈ S, ¬ HasDirectedConn G X z ∅ ∧ ¬ HasDirectedConn G Y z ∅ := by
  rw [isAdjustmentSet_iff_not_hasDirectedConn hG, and_iff_right hS]

/-- Symmetric sufficient adjustment set `S` for `X` and `Y` in `G`: `S` is an adjustment set for
`X` and `Y` that ancestrally blocks every confounding path between `X` and `Y`. -/
def IsSufficientAdjustmentSet (G : DirectedMixedGraph V) (X Y : V) (S : Set V) : Prop :=
  IsAdjustmentSet G X Y S ∧ ¬ HasConfPathConn G X Y S
lemma isSufficientAdjustmentSet_def (G : DirectedMixedGraph V) (X Y : V) (S : Set V) :
    IsSufficientAdjustmentSet G X Y S =
      (IsAdjustmentSet G X Y S ∧ ¬ HasConfPathConn G X Y S) := by rfl
@[simp, grind =] theorem isSufficientAdjustmentSet_iff {G : DirectedMixedGraph V} {X Y : V}
    {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔
      IsAdjustmentSet G X Y S ∧ ¬ HasConfPathConn G X Y S := by rfl

theorem IsSufficientAdjustmentSet.symm {G : DirectedMixedGraph V} {X Y : V} {S : Set V}
    (h : IsSufficientAdjustmentSet G X Y S) : IsSufficientAdjustmentSet G Y X S := by
  exact ⟨h.1.symm, fun hconn ↦ h.2 hconn.symm⟩
theorem isSufficientAdjustmentSet_comm {G : DirectedMixedGraph V} {X Y : V} {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ IsSufficientAdjustmentSet G Y X S := by
  exact ⟨IsSufficientAdjustmentSet.symm, IsSufficientAdjustmentSet.symm⟩

/-- Inclusion-minimal sufficient adjustment set `S` for `X` and `Y` in `G`. -/
def IsMinimalSufficientAdjustmentSet (G : DirectedMixedGraph V) (X Y : V) (S : Set V) : Prop :=
  IsSufficientAdjustmentSet G X Y S ∧ ∀ S', S' ⊂ S → ¬ IsSufficientAdjustmentSet G X Y S'
lemma isMinimalSufficientAdjustmentSet_def (G : DirectedMixedGraph V) (X Y : V) (S : Set V) :
    IsMinimalSufficientAdjustmentSet G X Y S =
      (IsSufficientAdjustmentSet G X Y S ∧
        ∀ S', S' ⊂ S → ¬ IsSufficientAdjustmentSet G X Y S') := by rfl
@[simp, grind =] theorem isMinimalSufficientAdjustmentSet_iff {G : DirectedMixedGraph V} {X Y : V}
    {S : Set V} :
    IsMinimalSufficientAdjustmentSet G X Y S ↔
      IsSufficientAdjustmentSet G X Y S ∧
        ∀ S', S' ⊂ S → ¬ IsSufficientAdjustmentSet G X Y S' := by rfl

theorem IsMinimalSufficientAdjustmentSet.symm {G : DirectedMixedGraph V} {X Y : V} {S : Set V}
    (h : IsMinimalSufficientAdjustmentSet G X Y S) :
    IsMinimalSufficientAdjustmentSet G Y X S := by
  exact ⟨h.1.symm, fun S' hS' hsub ↦ h.2 S' hS' hsub.symm⟩
theorem isMinimalSufficientAdjustmentSet_comm {G : DirectedMixedGraph V} {X Y : V} {S : Set V} :
    IsMinimalSufficientAdjustmentSet G X Y S ↔ IsMinimalSufficientAdjustmentSet G Y X S := by
  exact ⟨IsMinimalSufficientAdjustmentSet.symm, IsMinimalSufficientAdjustmentSet.symm⟩

end AdjustmentSets

section WalkBlockingAndSimpleWalks
variable {V : Type*}

/-- Non-ancestral walk blocking given `C`: `w` has an interior non-collider in `C` or an interior
collider outside `C`. -/
def IsWalkBlocked {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) (C : Set V) : Prop :=
  (∃ z ∈ w.nonColliders, z ∈ C) ∨ (∃ z ∈ w.colliders, z ∉ C)
lemma isWalkBlocked_def {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) (C : Set V) :
    IsWalkBlocked w C = ((∃ z ∈ w.nonColliders, z ∈ C) ∨ (∃ z ∈ w.colliders, z ∉ C)) := by rfl
@[simp, grind =] theorem isWalkBlocked_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B}
    {C : Set V} :
    IsWalkBlocked w C ↔ (∃ z ∈ w.nonColliders, z ∈ C) ∨ (∃ z ∈ w.colliders, z ∉ C) := by rfl

/-- Non-ancestral walk unblocking given `C`: every interior non-collider of `w` avoids `C` and
every interior collider of `w` lies directly in `C`. -/
def IsWalkUnblocked {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) (C : Set V) : Prop :=
  (∀ z ∈ w.nonColliders, z ∉ C) ∧ (∀ z ∈ w.colliders, z ∈ C)
lemma isWalkUnblocked_def {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) (C : Set V) :
    IsWalkUnblocked w C = ((∀ z ∈ w.nonColliders, z ∉ C) ∧ (∀ z ∈ w.colliders, z ∈ C)) := by rfl
@[simp, grind =] theorem isWalkUnblocked_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B}
    {C : Set V} :
    IsWalkUnblocked w C ↔ (∀ z ∈ w.nonColliders, z ∉ C) ∧ (∀ z ∈ w.colliders, z ∈ C) := by rfl

theorem not_isWalkBlocked_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B} {C : Set V} :
    ¬ IsWalkBlocked w C ↔ IsWalkUnblocked w C := by
  simp only [isWalkBlocked_iff, isWalkUnblocked_iff, not_or, not_exists, not_and]; push Not; rfl
theorem not_isWalkUnblocked_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B} {C : Set V} :
    ¬ IsWalkUnblocked w C ↔ IsWalkBlocked w C := by
  rw [← not_isWalkBlocked_iff, Classical.not_not]
theorem isWalkUnblocked_reverse_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B}
    {C : Set V} : IsWalkUnblocked w.reverse C ↔ IsWalkUnblocked w C := by simp [isWalkUnblocked_iff]
theorem isWalkBlocked_reverse_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B}
    {C : Set V} : IsWalkBlocked w.reverse C ↔ IsWalkBlocked w C := by simp [isWalkBlocked_iff]

theorem IsWalkUnblocked.isAncestrallyUnblocked {G : DirectedMixedGraph V} {A B : V}
    {w : G.Walk A B} {C : Set V} (hw : IsWalkUnblocked w C) :
    w.IsAncestrallyUnblocked C := by
  rw [Walk.isAncestrallyUnblocked_iff]
  exact ⟨hw.1, fun z hz ↦ G.subset_ancestorSet C (hw.2 z hz)⟩

theorem isWalkUnblocked_iff_isAncestrallyUnblocked_of_isColliderFree {G : DirectedMixedGraph V}
    {A B : V} {w : G.Walk A B} {C : Set V} (hw : w.IsColliderFree) :
    IsWalkUnblocked w C ↔ w.IsAncestrallyUnblocked C := by
  rw [isWalkUnblocked_iff, Walk.isAncestrallyUnblocked_iff, Walk.isColliderFree_iff.mp hw]; simp

/-- Endpoint-simple mixed walk: a positive-length walk between distinct endpoints `A ≠ B` whose
strict interior visits neither `A` nor `B`. -/
def IsSimpleWalk {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) : Prop :=
  0 < w.length ∧ A ≠ B ∧ A ∉ w.interiorSupport ∧ B ∉ w.interiorSupport
lemma isSimpleWalk_def {G : DirectedMixedGraph V} {A B : V} (w : G.Walk A B) :
    IsSimpleWalk w = (0 < w.length ∧ A ≠ B ∧ A ∉ w.interiorSupport ∧ B ∉ w.interiorSupport) := by
  rfl
@[simp, grind =] theorem isSimpleWalk_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B} :
    IsSimpleWalk w ↔ 0 < w.length ∧ A ≠ B ∧ A ∉ w.interiorSupport ∧ B ∉ w.interiorSupport := by rfl

theorem IsSimpleWalk.of_isPath {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B}
    (hl : 0 < p.length) (hp : p.IsPath) : IsSimpleWalk p := by
  have hne : A ≠ B := hp.ne_of_length_pos hl
  rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat hl] at hp
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or,
    List.nodup_append] at hp
  exact ⟨hl, hne, hp.1.1, fun hB ↦ hp.2.2.2 B hB B rfl rfl⟩

theorem isSimpleWalk_reverse_iff {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B} :
    IsSimpleWalk w.reverse ↔ IsSimpleWalk w := by
  simp only [isSimpleWalk_iff, Walk.length_reverse, ne_comm, Walk.interiorSupport_reverse,
    List.mem_reverse]; tauto
theorem IsSimpleWalk.reverse {G : DirectedMixedGraph V} {A B : V} {w : G.Walk A B}
    (hw : IsSimpleWalk w) : IsSimpleWalk w.reverse := by exact isSimpleWalk_reverse_iff.mpr hw

/-- For a positive-length walk `w : G.Walk A B`, `IsSimpleWalk w` holds iff `A` and `B` each appear
with multiplicity `1` in `w.support`. -/
theorem isSimpleWalk_iff_count [DecidableEq V] {G : DirectedMixedGraph V} {A B : V}
    {w : G.Walk A B} (hl : 0 < w.length) :
    IsSimpleWalk w ↔ w.support.count A = 1 ∧ w.support.count B = 1 := by
  rw [isSimpleWalk_iff, Walk.support_eq_cons_interiorSupport_concat hl]
  by_cases hAB : A = B <;> simp [hAB, Ne.symm, hl, List.count_eq_zero]

/-- The set $\mathcal{W}[A \mathrel{\bowtie} B \mid C]$ of positive-length walks from `A` to `B` in
`G` that are non-ancestrally unblocked given `C`. -/
def unblockedWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w : G.Walk A B | 0 < w.length ∧ IsWalkUnblocked w C}
lemma unblockedWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedWalks G A B C = {w : G.Walk A B | 0 < w.length ∧ IsWalkUnblocked w C} := by rfl
@[simp, grind =] theorem mem_unblockedWalks_iff {G : DirectedMixedGraph V} {A B : V} {C : Set V}
    {w : G.Walk A B} :
    w ∈ unblockedWalks G A B C ↔ 0 < w.length ∧ IsWalkUnblocked w C := by rfl

/-- The set $\mathcal{W}[A \rightsquigarrow B \mid C]$ of positive-length directed walks from `A`
to `B` in `G` that are non-ancestrally unblocked given `C`. -/
def unblockedDirectedWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w ∈ unblockedWalks G A B C | w.IsDirected}
lemma unblockedDirectedWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedDirectedWalks G A B C = {w ∈ unblockedWalks G A B C | w.IsDirected} := by rfl
@[simp, grind =] theorem mem_unblockedDirectedWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedDirectedWalks G A B C ↔ w ∈ unblockedWalks G A B C ∧ w.IsDirected := by rfl

/-- The set $\mathcal{W}[A \leftrightsquigarrow B \mid C]$ of positive-length walks from `A` to `B`
with arrowheads at both endpoints that are non-ancestrally unblocked given `C`. -/
def unblockedConfWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w ∈ unblockedWalks G A B C | w.hasInitHead = true ∧ w.hasTermHead = true}
lemma unblockedConfWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedConfWalks G A B C =
      {w ∈ unblockedWalks G A B C | w.hasInitHead = true ∧ w.hasTermHead = true} := by rfl
@[simp, grind =] theorem mem_unblockedConfWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedConfWalks G A B C ↔
      w ∈ unblockedWalks G A B C ∧ w.hasInitHead = true ∧ w.hasTermHead = true := by rfl

/-- The set of collider-free walks in `unblockedConfWalks G A B C`. -/
def unblockedConfArcWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w ∈ unblockedConfWalks G A B C | w.IsColliderFree}
lemma unblockedConfArcWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedConfArcWalks G A B C =
      {w ∈ unblockedConfWalks G A B C | w.IsColliderFree} := by rfl
@[simp, grind =] theorem mem_unblockedConfArcWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedConfArcWalks G A B C ↔
      w ∈ unblockedConfWalks G A B C ∧ w.IsColliderFree := by rfl

/-- The set $\mathcal{W}^s[A \mathrel{\bowtie} B \mid C]$ of endpoint-simple walks in
`unblockedWalks G A B C`. -/
def unblockedSimpleWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w ∈ unblockedWalks G A B C | IsSimpleWalk w}
lemma unblockedSimpleWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedSimpleWalks G A B C = {w ∈ unblockedWalks G A B C | IsSimpleWalk w} := by rfl
@[simp, grind =] theorem mem_unblockedSimpleWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedSimpleWalks G A B C ↔ w ∈ unblockedWalks G A B C ∧ IsSimpleWalk w := by rfl

/-- The set $\mathcal{W}^s[A \rightsquigarrow B \mid C]$ of endpoint-simple walks in
`unblockedDirectedWalks G A B C`. -/
def unblockedSimpleDirectedWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    Set (G.Walk A B) :=
  {w ∈ unblockedDirectedWalks G A B C | IsSimpleWalk w}
lemma unblockedSimpleDirectedWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedSimpleDirectedWalks G A B C =
      {w ∈ unblockedDirectedWalks G A B C | IsSimpleWalk w} := by rfl
@[simp, grind =] theorem mem_unblockedSimpleDirectedWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedSimpleDirectedWalks G A B C ↔
      w ∈ unblockedDirectedWalks G A B C ∧ IsSimpleWalk w := by rfl

/-- The set $\mathcal{W}^s[A \leftrightsquigarrow B \mid C]$ of endpoint-simple walks in
`unblockedConfWalks G A B C`. -/
def unblockedSimpleConfWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) : Set (G.Walk A B) :=
  {w ∈ unblockedConfWalks G A B C | IsSimpleWalk w}
lemma unblockedSimpleConfWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedSimpleConfWalks G A B C =
      {w ∈ unblockedConfWalks G A B C | IsSimpleWalk w} := by rfl
@[simp, grind =] theorem mem_unblockedSimpleConfWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedSimpleConfWalks G A B C ↔
      w ∈ unblockedConfWalks G A B C ∧ IsSimpleWalk w := by rfl

/-- The set of endpoint-simple walks in `unblockedConfArcWalks G A B C`. -/
def unblockedSimpleConfArcWalks (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    Set (G.Walk A B) :=
  {w ∈ unblockedConfArcWalks G A B C | IsSimpleWalk w}
lemma unblockedSimpleConfArcWalks_def (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedSimpleConfArcWalks G A B C =
      {w ∈ unblockedConfArcWalks G A B C | IsSimpleWalk w} := by rfl
@[simp, grind =] theorem mem_unblockedSimpleConfArcWalks_iff {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} {w : G.Walk A B} :
    w ∈ unblockedSimpleConfArcWalks G A B C ↔
      w ∈ unblockedConfArcWalks G A B C ∧ IsSimpleWalk w := by rfl

theorem unblockedConfoundingArcs_subset_unblockedSimpleConfArcWalks (G : DirectedMixedGraph V)
    (A B : V) (C : Set V) :
    unblockedConfoundingArcs G A B C ⊆ unblockedSimpleConfArcWalks G A B C := by
  rintro p ⟨⟨hl, hp, hi, ht, hcf⟩, hu⟩
  exact ⟨⟨⟨⟨hl, (isWalkUnblocked_iff_isAncestrallyUnblocked_of_isColliderFree hcf).mpr hu⟩, hi, ht⟩,
    hcf⟩, IsSimpleWalk.of_isPath hl hp⟩
theorem unblockedConfoundingArcs_subset_unblockedConfArcWalks (G : DirectedMixedGraph V)
    (A B : V) (C : Set V) :
    unblockedConfoundingArcs G A B C ⊆ unblockedConfArcWalks G A B C := by
  exact fun _ hp ↦ (unblockedConfoundingArcs_subset_unblockedSimpleConfArcWalks G A B C hp).1
theorem unblockedDirectedPaths_subset_unblockedSimpleDirectedWalks (G : DirectedMixedGraph V)
    (A B : V) (C : Set V) :
    unblockedDirectedPaths G A B C ⊆ unblockedSimpleDirectedWalks G A B C := by
  rintro p ⟨⟨hl, hp, hdir⟩, hu⟩
  exact ⟨⟨⟨hl, (isWalkUnblocked_iff_isAncestrallyUnblocked_of_isColliderFree
    hdir.isColliderFree).mpr hu⟩, hdir⟩, IsSimpleWalk.of_isPath hl hp⟩

/-- Existence of a positive-length purely bidirected path between `A` and `B` in `G`. -/
def HasBidirectedPath (G : DirectedMixedGraph V) (A B : V) : Prop :=
  ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.IsBidirected
lemma hasBidirectedPath_def (G : DirectedMixedGraph V) (A B : V) :
    HasBidirectedPath G A B = ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.IsBidirected := by rfl
@[simp, grind =] theorem hasBidirectedPath_iff {G : DirectedMixedGraph V} {A B : V} :
    HasBidirectedPath G A B ↔ ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.IsBidirected := by rfl

theorem HasBidirectedPath.symm {G : DirectedMixedGraph V} {A B : V}
    (h : HasBidirectedPath G A B) : HasBidirectedPath G B A := by
  obtain ⟨p, hl, hp, hbi⟩ := h
  exact ⟨p.reverse, by simpa using hl, hp.reverse, Walk.isBidirected_reverse_iff.mpr hbi⟩
theorem hasBidirectedPath_comm {G : DirectedMixedGraph V} {A B : V} :
    HasBidirectedPath G A B ↔ HasBidirectedPath G B A := by
  exact ⟨HasBidirectedPath.symm, HasBidirectedPath.symm⟩
theorem HasBidirectedPath.ne {G : DirectedMixedGraph V} {A B : V}
    (h : HasBidirectedPath G A B) : A ≠ B := by
  obtain ⟨p, hl, hp, _⟩ := h; exact hp.ne_of_length_pos hl

/-- For distinct vertices `A ≠ B`, `HasBidirectedPath G A B` holds iff `G.SameDistrict A B`. -/
theorem hasBidirectedPath_iff_sameDistrict {G : DirectedMixedGraph V} {A B : V} (hne : A ≠ B) :
    HasBidirectedPath G A B ↔ G.SameDistrict A B := by
  refine ⟨fun ⟨p, _, _, hbi⟩ ↦ hbi.sameDistrict, fun hsd ↦ ?_⟩
  obtain ⟨p, hp, hbi⟩ := Walk.exists_isBidirected_isPath_of_sameDistrict hsd
  exact ⟨p, Walk.length_pos_of_ne hne p, hp, hbi⟩

/-- Collider-connectedness between `A` and `B` in `G`: existence of a positive-length path between
`A` and `B` whose strict interior vertices are all colliders (`p.nonColliders = []`). -/
def IsColliderConnected (G : DirectedMixedGraph V) (A B : V) : Prop :=
  ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.nonColliders = []
lemma isColliderConnected_def (G : DirectedMixedGraph V) (A B : V) :
    IsColliderConnected G A B =
      ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.nonColliders = [] := by rfl
@[simp, grind =] theorem isColliderConnected_iff {G : DirectedMixedGraph V} {A B : V} :
    IsColliderConnected G A B ↔
      ∃ p : G.Walk A B, 0 < p.length ∧ p.IsPath ∧ p.nonColliders = [] := by rfl

theorem IsColliderConnected.symm {G : DirectedMixedGraph V} {A B : V}
    (h : IsColliderConnected G A B) : IsColliderConnected G B A := by
  obtain ⟨p, hl, hp, hnc⟩ := h
  exact ⟨p.reverse, by simpa using hl, hp.reverse, by simp [hnc]⟩
theorem isColliderConnected_comm {G : DirectedMixedGraph V} {A B : V} :
    IsColliderConnected G A B ↔ IsColliderConnected G B A := by
  exact ⟨IsColliderConnected.symm, IsColliderConnected.symm⟩
theorem IsColliderConnected.ne {G : DirectedMixedGraph V} {A B : V}
    (h : IsColliderConnected G A B) : A ≠ B := by
  obtain ⟨p, hl, hp, _⟩ := h; exact hp.ne_of_length_pos hl

private lemma nonColliders_eq_nil_of_isBidirected {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} (hp : p.IsBidirected) : p.nonColliders = [] := by
  induction p with
  | nil => exact Walk.nonColliders_nil
  | cons s₁ q ih =>
    obtain ⟨hs₁, hq⟩ := Walk.isBidirected_cons.mp hp
    cases q with
    | nil => exact Walk.nonColliders_cons_nil s₁
    | cons s₂ r =>
      obtain ⟨hs₂, _⟩ := Walk.isBidirected_cons.mp hq
      obtain ⟨_, ht⟩ := Step.isBidir_iff_hasInitHead_and_hasTermHead.mp hs₁
      obtain ⟨hi, _⟩ := Step.isBidir_iff_hasInitHead_and_hasTermHead.mp hs₂
      rw [Walk.nonColliders_cons_cons, ht, hi]
      simpa using ih hq

theorem HasBidirectedPath.isColliderConnected {G : DirectedMixedGraph V} {A B : V}
    (h : HasBidirectedPath G A B) : IsColliderConnected G A B := by
  obtain ⟨p, hl, hp, hbi⟩ := h
  exact ⟨p, hl, hp, nonColliders_eq_nil_of_isBidirected hbi⟩

end WalkBlockingAndSimpleWalks

section PrimaryAdjustmentSets
variable {V : Type*}

/-- Primary adjustment set `C` for `A` and `B` relative to `S` in `G`: `C` is an adjustment set for
`A` and `B` such that `S ∪ C` ancestrally blocks all confounding arcs between `A` and `B`. -/
def IsPrimaryAdjustmentSet (G : DirectedMixedGraph V) (A B : V) (S C : Set V) : Prop :=
  IsAdjustmentSet G A B C ∧ ¬ HasConfArcConn G A B (S ∪ C)
lemma isPrimaryAdjustmentSet_def (G : DirectedMixedGraph V) (A B : V) (S C : Set V) :
    IsPrimaryAdjustmentSet G A B S C =
      (IsAdjustmentSet G A B C ∧ ¬ HasConfArcConn G A B (S ∪ C)) := by rfl
@[simp, grind =] theorem isPrimaryAdjustmentSet_iff {G : DirectedMixedGraph V} {A B : V}
    {S C : Set V} :
    IsPrimaryAdjustmentSet G A B S C ↔
      IsAdjustmentSet G A B C ∧ ¬ HasConfArcConn G A B (S ∪ C) := by rfl

theorem IsPrimaryAdjustmentSet.symm {G : DirectedMixedGraph V} {A B : V} {S C : Set V}
    (h : IsPrimaryAdjustmentSet G A B S C) : IsPrimaryAdjustmentSet G B A S C := by
  exact ⟨h.1.symm, fun hconn ↦ h.2 hconn.symm⟩
theorem isPrimaryAdjustmentSet_comm {G : DirectedMixedGraph V} {A B : V} {S C : Set V} :
    IsPrimaryAdjustmentSet G A B S C ↔ IsPrimaryAdjustmentSet G B A S C := by
  exact ⟨IsPrimaryAdjustmentSet.symm, IsPrimaryAdjustmentSet.symm⟩
theorem IsSufficientAdjustmentSet.isPrimaryAdjustmentSet_empty {G : DirectedMixedGraph V} {A B : V}
    {C : Set V} (h : IsSufficientAdjustmentSet G A B C) :
    IsPrimaryAdjustmentSet G A B ∅ C := by
  refine ⟨h.1, ?_⟩; rw [empty_union]; exact fun harc ↦ h.2 harc.to_hasConfPathConn

/-- Inclusion-minimal primary adjustment set `C` for `A` and `B` relative to `S` in `G`. -/
def IsMinimalPrimaryAdjustmentSet (G : DirectedMixedGraph V) (A B : V) (S C : Set V) : Prop :=
  IsPrimaryAdjustmentSet G A B S C ∧ ∀ C', C' ⊂ C → ¬ IsPrimaryAdjustmentSet G A B S C'
lemma isMinimalPrimaryAdjustmentSet_def (G : DirectedMixedGraph V) (A B : V) (S C : Set V) :
    IsMinimalPrimaryAdjustmentSet G A B S C =
      (IsPrimaryAdjustmentSet G A B S C ∧
        ∀ C', C' ⊂ C → ¬ IsPrimaryAdjustmentSet G A B S C') := by rfl
@[simp, grind =] theorem isMinimalPrimaryAdjustmentSet_iff {G : DirectedMixedGraph V} {A B : V}
    {S C : Set V} :
    IsMinimalPrimaryAdjustmentSet G A B S C ↔
      IsPrimaryAdjustmentSet G A B S C ∧
        ∀ C', C' ⊂ C → ¬ IsPrimaryAdjustmentSet G A B S C' := by rfl

theorem IsMinimalPrimaryAdjustmentSet.symm {G : DirectedMixedGraph V} {A B : V} {S C : Set V}
    (h : IsMinimalPrimaryAdjustmentSet G A B S C) :
    IsMinimalPrimaryAdjustmentSet G B A S C := by
  exact ⟨h.1.symm, fun C' hC' hsub ↦ h.2 C' hC' hsub.symm⟩
theorem isMinimalPrimaryAdjustmentSet_comm {G : DirectedMixedGraph V} {A B : V} {S C : Set V} :
    IsMinimalPrimaryAdjustmentSet G A B S C ↔ IsMinimalPrimaryAdjustmentSet G B A S C := by
  exact ⟨IsMinimalPrimaryAdjustmentSet.symm, IsMinimalPrimaryAdjustmentSet.symm⟩

/-- Target-admissible primary adjustment set `C` for `(A, B)` relative to `S` with respect to
target pair `(X, Y)` in `G`: `C` avoids `{A, B}`, is a valid adjustment set for `(X, Y)`, and
blocks all confounding arcs between `A` and `B` given `S ∪ C`. -/
def IsTargetPrimaryAdjustmentSet (G : DirectedMixedGraph V) (X Y A B : V) (S C : Set V) : Prop :=
  C ⊆ ({A, B} : Set V)ᶜ ∧ IsAdjustmentSet G X Y C ∧ ¬ HasConfArcConn G A B (S ∪ C)
lemma isTargetPrimaryAdjustmentSet_def (G : DirectedMixedGraph V) (X Y A B : V) (S C : Set V) :
    IsTargetPrimaryAdjustmentSet G X Y A B S C =
      (C ⊆ ({A, B} : Set V)ᶜ ∧ IsAdjustmentSet G X Y C ∧ ¬ HasConfArcConn G A B (S ∪ C)) := by rfl
@[grind =] theorem isTargetPrimaryAdjustmentSet_iff {G : DirectedMixedGraph V} {X Y A B : V}
    {S C : Set V} :
    IsTargetPrimaryAdjustmentSet G X Y A B S C ↔
      C ⊆ ({A, B} : Set V)ᶜ ∧ IsAdjustmentSet G X Y C ∧ ¬ HasConfArcConn G A B (S ∪ C) := by rfl

@[simp] theorem isTargetPrimaryAdjustmentSet_self_iff {G : DirectedMixedGraph V} {X Y : V}
    {S C : Set V} :
    IsTargetPrimaryAdjustmentSet G X Y X Y S C ↔ IsPrimaryAdjustmentSet G X Y S C := by
  rw [isTargetPrimaryAdjustmentSet_iff, isPrimaryAdjustmentSet_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1, h2⟩⟩

theorem IsTargetPrimaryAdjustmentSet.symm_target {G : DirectedMixedGraph V} {X Y A B : V}
    {S C : Set V} (h : IsTargetPrimaryAdjustmentSet G X Y A B S C) :
    IsTargetPrimaryAdjustmentSet G Y X A B S C := by
  exact ⟨h.1, h.2.1.symm, h.2.2⟩
theorem IsTargetPrimaryAdjustmentSet.symm_pair {G : DirectedMixedGraph V} {X Y A B : V}
    {S C : Set V} (h : IsTargetPrimaryAdjustmentSet G X Y A B S C) :
    IsTargetPrimaryAdjustmentSet G X Y B A S C := by
  rcases h with ⟨hsub, hadj, hnconn⟩; rw [pair_comm] at hsub
  exact ⟨hsub, hadj, fun hc ↦ hnconn hc.symm⟩

/-- Inclusion-minimal target-admissible primary adjustment set `C` for `(A, B)` relative to `S`
with respect to target pair `(X, Y)` in `G`. -/
def IsMinimalTargetPrimaryAdjustmentSet (G : DirectedMixedGraph V) (X Y A B : V) (S C : Set V) :
    Prop :=
  IsTargetPrimaryAdjustmentSet G X Y A B S C ∧
    ∀ C', C' ⊂ C → ¬ IsTargetPrimaryAdjustmentSet G X Y A B S C'
lemma isMinimalTargetPrimaryAdjustmentSet_def (G : DirectedMixedGraph V) (X Y A B : V)
    (S C : Set V) :
    IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C =
      (IsTargetPrimaryAdjustmentSet G X Y A B S C ∧
        ∀ C', C' ⊂ C → ¬ IsTargetPrimaryAdjustmentSet G X Y A B S C') := by rfl
@[grind =] theorem isMinimalTargetPrimaryAdjustmentSet_iff {G : DirectedMixedGraph V}
    {X Y A B : V} {S C : Set V} :
    IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C ↔
      IsTargetPrimaryAdjustmentSet G X Y A B S C ∧
        ∀ C', C' ⊂ C → ¬ IsTargetPrimaryAdjustmentSet G X Y A B S C' := by rfl

@[simp] theorem isMinimalTargetPrimaryAdjustmentSet_self_iff {G : DirectedMixedGraph V} {X Y : V}
    {S C : Set V} :
    IsMinimalTargetPrimaryAdjustmentSet G X Y X Y S C ↔
      IsMinimalPrimaryAdjustmentSet G X Y S C := by
  simp [isMinimalTargetPrimaryAdjustmentSet_iff, isMinimalPrimaryAdjustmentSet_iff]

theorem IsMinimalTargetPrimaryAdjustmentSet.symm_target {G : DirectedMixedGraph V} {X Y A B : V}
    {S C : Set V} (h : IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C) :
    IsMinimalTargetPrimaryAdjustmentSet G Y X A B S C := by
  exact ⟨h.1.symm_target, fun C' hC' hsub ↦ h.2 C' hC' hsub.symm_target⟩
theorem IsMinimalTargetPrimaryAdjustmentSet.symm_pair {G : DirectedMixedGraph V} {X Y A B : V}
    {S C : Set V} (h : IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C) :
    IsMinimalTargetPrimaryAdjustmentSet G X Y B A S C := by
  exact ⟨h.1.symm_pair, fun C' hC' hsub ↦ h.2 C' hC' hsub.symm_pair⟩

end PrimaryAdjustmentSets

end Papers.arxiv_2309_06053
