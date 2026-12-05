module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Tree

/-!
# Cohesive-Ends, DNA Tiles, Pots, and Multigraph Assembly Designs

This module formalizes the foundational tile, pot, and multigraph assembly-design structures from
Cory Johnson and Andrew Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled
DNA Complexes* (`arXiv:2310.04398v1`, Section 2, `DNA_Graphs.tex` lines 7--48).

Branched DNA junction molecules are modeled as tiles (`Tile`) carrying finite multisets of
complementary cohesive-ends (`CohesiveEnd`), pots (`IsPot`) are sets of tiles closed under
cohesive-end complementation, and complete self-assembled complexes carry edge orientations and
bond-type assignments (`AssemblyDesign`) associating a tile `tileAt` to each vertex and an
assembling pot `assemblingPot` to the multigraph.

## Main declarations

* `Papers.«arxiv-2310.04398».CohesiveEnd`, `Papers.«arxiv-2310.04398».Tile`,
  `Papers.«arxiv-2310.04398».IsPot`: cohesive-ends with complementation, DNA tiles as cohesive-end
  multisets with arm/polarity counts and net charges, pure-polarity tiles, and pots.
* `Papers.«arxiv-2310.04398».ofDirectedEdges`,
  `Papers.«arxiv-2310.04398».ofDirectedEdgesOrientation`: multigraph and canonical orientation
  constructed from explicit source and target maps.
* `Papers.«arxiv-2310.04398».AssemblyDesign`, `Papers.«arxiv-2310.04398».AssemblyDesign.tileAt`,
  `Papers.«arxiv-2310.04398».AssemblyDesign.assemblingPot`,
  `Papers.«arxiv-2310.04398».AssemblyDesign.tileCount`: multigraph assembly designs, vertex tiles,
  assembling pots, tile counts, isomorphism transport, and closed-subgraph restriction.

## Source correspondence

Source file: `DNA_Graphs.tex` (`\label{sec:DNAcomplexes}`):

* `\label{defn:main}` and assembling-pot definition (`DNA_Graphs.tex` lines 7--29):
  `CohesiveEnd`, `Tile`, `IsPot`, `ofDirectedEdges`, `ofDirectedEdgesOrientation`,
  `AssemblyDesign`, `AssemblyDesign.tileAt`, `AssemblyDesign.assemblingPot`,
  `AssemblyDesign.tileCount`, `AssemblyDesign.mapIso`, `AssemblyDesign.restrictClosed`.
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe u v u' v' w

/-! ### Cohesive-Ends, Tiles, and Pots -/

/-- A cohesive-end (arm) of a branched DNA junction molecule over bond-edge types `ι`: either an
unhatted cohesive-end `unhat i` ($a_i$) or a complementary hatted cohesive-end `hat i`
($\hat{a}_i$). -/
inductive CohesiveEnd (ι : Type w) : Type w
  /-- Unhatted cohesive-end $a_i$ of bond-edge type `i`, directed away from its vertex. -/
  | unhat (i : ι) : CohesiveEnd ι
  /-- Hatted cohesive-end $\hat{a}_i$ of bond-edge type `i`, directed toward its vertex. -/
  | hat (i : ι) : CohesiveEnd ι
  deriving DecidableEq

namespace CohesiveEnd

variable {ι : Type w}

/-- Complementary cohesive-end exchanging `unhat i` ($a_i$) and `hat i` ($\hat{a}_i$). -/
def complement : CohesiveEnd ι → CohesiveEnd ι
  | .unhat i => .hat i
  | .hat i => .unhat i

theorem complement_def (c : CohesiveEnd ι) :
    c.complement = match c with | .unhat i => .hat i | .hat i => .unhat i := (rfl)
@[simp, grind =] theorem complement_unhat (i : ι) : (unhat i).complement = hat i := (rfl)
@[simp, grind =] theorem complement_hat (i : ι) : (hat i).complement = unhat i := (rfl)
@[simp, grind =] theorem complement_complement (c : CohesiveEnd ι) :
    c.complement.complement = c := by cases c <;> rfl
theorem complement_involutive : Function.Involutive (complement (ι := ι)) := complement_complement
theorem complement_bijective : Function.Bijective (complement (ι := ι)) :=
  complement_involutive.bijective
@[simp] theorem complement_inj {c₁ c₂ : CohesiveEnd ι} :
    c₁.complement = c₂.complement ↔ c₁ = c₂ := complement_involutive.injective.eq_iff
theorem complement_ne_self (c : CohesiveEnd ι) : c.complement ≠ c := by cases c <;> simp

/-- Bundled involutive equivalence sending each cohesive-end to its complement. -/
def complementEquiv (ι : Type w) : CohesiveEnd ι ≃ CohesiveEnd ι :=
  complement_involutive.toPerm complement

@[simp, grind =] theorem complementEquiv_apply (c : CohesiveEnd ι) :
    complementEquiv ι c = c.complement := (rfl)
@[simp, grind =] theorem complementEquiv_symm (ι : Type w) :
    (complementEquiv ι).symm = complementEquiv ι := by ext c; rfl

/-- Underlying bond-edge type of a cohesive-end, forgetting polarity. -/
def bondType : CohesiveEnd ι → ι
  | .unhat i => i
  | .hat i => i

theorem bondType_def (c : CohesiveEnd ι) :
    c.bondType = match c with | .unhat i => i | .hat i => i := (rfl)
@[simp, grind =] theorem bondType_unhat (i : ι) : (unhat i).bondType = i := (rfl)
@[simp, grind =] theorem bondType_hat (i : ι) : (hat i).bondType = i := (rfl)
@[simp, grind =] theorem bondType_complement (c : CohesiveEnd ι) :
    c.complement.bondType = c.bondType := by cases c <;> rfl

/-- Predicate stating that a cohesive-end is unhatted ($a_i$). -/
def IsUnhat : CohesiveEnd ι → Prop
  | .unhat _ => True
  | .hat _ => False

/-- Predicate stating that a cohesive-end is hatted ($\hat{a}_i$). -/
def IsHat : CohesiveEnd ι → Prop
  | .unhat _ => False
  | .hat _ => True

@[simp] theorem isUnhat_unhat (i : ι) : (unhat i).IsUnhat := trivial
@[simp] theorem not_isUnhat_hat (i : ι) : ¬ (hat i).IsUnhat := not_false
@[simp] theorem isHat_hat (i : ι) : (hat i).IsHat := trivial
@[simp] theorem not_isHat_unhat (i : ι) : ¬ (unhat i).IsHat := not_false
@[simp, grind =] theorem isUnhat_complement_iff (c : CohesiveEnd ι) :
    c.complement.IsUnhat ↔ c.IsHat := by cases c <;> simp
@[simp, grind =] theorem isHat_complement_iff (c : CohesiveEnd ι) :
    c.complement.IsHat ↔ c.IsUnhat := by cases c <;> simp
@[simp, grind =] theorem not_isUnhat_iff (c : CohesiveEnd ι) :
    ¬ c.IsUnhat ↔ c.IsHat := by cases c <;> simp
@[simp, grind =] theorem not_isHat_iff (c : CohesiveEnd ι) :
    ¬ c.IsHat ↔ c.IsUnhat := by cases c <;> simp

end CohesiveEnd

/-- A DNA tile over bond-edge types `ι`, modeled as a finite multiset of cohesive-ends (arms). -/
@[ext]
structure Tile (ι : Type w) where
  /-- Multiset of cohesive-end arms carried by the tile. -/
  arms : Multiset (CohesiveEnd ι)

namespace Tile

variable {ι : Type w}

/-- Total number of cohesive-end arms on a tile ($k$ for a $k$-armed branched junction molecule). -/
def armCount (t : Tile ι) : ℕ := t.arms.card

theorem armCount_def (t : Tile ι) : t.armCount = t.arms.card := (rfl)
@[simp, grind =] theorem armCount_mk (s : Multiset (CohesiveEnd ι)) :
    (Tile.mk s).armCount = s.card := (rfl)

/-- Multiplicity $A_{i,t}$ of the unhatted cohesive-end $a_i$ on tile `t`. -/
noncomputable def unhatCount (t : Tile ι) (i : ι) : ℕ :=
  @Multiset.count (CohesiveEnd ι) (Classical.typeDecidableEq _) (.unhat i) t.arms

/-- Multiplicity $\hat{A}_{i,t}$ of the hatted cohesive-end $\hat{a}_i$ on tile `t`. -/
noncomputable def hatCount (t : Tile ι) (i : ι) : ℕ :=
  @Multiset.count (CohesiveEnd ι) (Classical.typeDecidableEq _) (.hat i) t.arms

theorem unhatCount_eq_count [DecidableEq ι] (t : Tile ι) (i : ι) :
    t.unhatCount i = t.arms.count (.unhat i) := by unfold unhatCount; congr!
theorem hatCount_eq_count [DecidableEq ι] (t : Tile ι) (i : ι) :
    t.hatCount i = t.arms.count (.hat i) := by unfold hatCount; congr!

/-- Net cohesive-end charge $z_{i,t} = A_{i,t} - \hat{A}_{i,t} \in \mathbb{Z}$ of bond-edge type `i`
on tile `t`. -/
noncomputable def netCharge (t : Tile ι) (i : ι) : ℤ := (t.unhatCount i : ℤ) - (t.hatCount i : ℤ)
theorem netCharge_def (t : Tile ι) (i : ι) :
    t.netCharge i = (t.unhatCount i : ℤ) - (t.hatCount i : ℤ) := (rfl)

/-- Two tiles are equal if and only if they agree on `unhatCount` and `hatCount` for every `i`. -/
theorem ext_counts {t₁ t₂ : Tile ι} :
    t₁ = t₂ ↔ (∀ i, t₁.unhatCount i = t₂.unhatCount i) ∧ (∀ i, t₁.hatCount i = t₂.hatCount i) := by
  classical
  simp only [Tile.ext_iff, Multiset.ext, unhatCount_eq_count, hatCount_eq_count]
  exact ⟨fun h ↦ ⟨fun i ↦ h (.unhat i), fun i ↦ h (.hat i)⟩,
    fun ⟨hu, hh⟩ c ↦ CohesiveEnd.casesOn c hu hh⟩
theorem ext_of_counts {t₁ t₂ : Tile ι} (hu : ∀ i, t₁.unhatCount i = t₂.unhatCount i)
    (hh : ∀ i, t₁.hatCount i = t₂.hatCount i) : t₁ = t₂ := ext_counts.mpr ⟨hu, hh⟩

@[simp, grind =] theorem unhat_mem_arms_iff {t : Tile ι} {i : ι} :
    CohesiveEnd.unhat i ∈ t.arms ↔ 0 < t.unhatCount i := by
  classical rw [unhatCount_eq_count, Multiset.count_pos]
@[simp, grind =] theorem hat_mem_arms_iff {t : Tile ι} {i : ι} :
    CohesiveEnd.hat i ∈ t.arms ↔ 0 < t.hatCount i := by
  classical rw [hatCount_eq_count, Multiset.count_pos]
theorem unhatCount_eq_zero_iff {t : Tile ι} {i : ι} :
    t.unhatCount i = 0 ↔ CohesiveEnd.unhat i ∉ t.arms := by
  classical rw [unhatCount_eq_count, Multiset.count_eq_zero]
theorem hatCount_eq_zero_iff {t : Tile ι} {i : ι} :
    t.hatCount i = 0 ↔ CohesiveEnd.hat i ∉ t.arms := by
  classical rw [hatCount_eq_count, Multiset.count_eq_zero]

/-- Pure unhatted tile $\{a_i^k\}$ carrying `k` copies of `CohesiveEnd.unhat i`. -/
def pureUnhat (i : ι) (k : ℕ) : Tile ι := ⟨Multiset.replicate k (.unhat i)⟩
/-- Pure hatted tile $\{\hat{a}_i^k\}$ carrying `k` copies of `CohesiveEnd.hat i`. -/
def pureHat (i : ι) (k : ℕ) : Tile ι := ⟨Multiset.replicate k (.hat i)⟩

theorem pureUnhat_def (i : ι) (k : ℕ) : pureUnhat i k = ⟨.replicate k (.unhat i)⟩ := (rfl)
theorem pureHat_def (i : ι) (k : ℕ) : pureHat i k = ⟨.replicate k (.hat i)⟩ := (rfl)
@[simp, grind =] theorem arms_pureUnhat (i : ι) (k : ℕ) :
    (pureUnhat i k).arms = Multiset.replicate k (.unhat i) := (rfl)
@[simp, grind =] theorem arms_pureHat (i : ι) (k : ℕ) :
    (pureHat i k).arms = Multiset.replicate k (.hat i) := (rfl)
@[simp, grind =] theorem armCount_pureUnhat (i : ι) (k : ℕ) : (pureUnhat i k).armCount = k := by
  simp [armCount_def]
@[simp, grind =] theorem armCount_pureHat (i : ι) (k : ℕ) : (pureHat i k).armCount = k := by
  simp [armCount_def]
@[simp, grind =] theorem unhatCount_pureUnhat_self (i : ι) (k : ℕ) :
    (pureUnhat i k).unhatCount i = k := by
  classical rw [unhatCount_eq_count, arms_pureUnhat, Multiset.count_replicate_self]
theorem unhatCount_pureUnhat_of_ne {i j : ι} (h : i ≠ j) (k : ℕ) :
    (pureUnhat i k).unhatCount j = 0 := by
  rw [unhatCount_eq_zero_iff, arms_pureUnhat, Multiset.mem_replicate]
  rintro ⟨_, heq⟩; exact h (CohesiveEnd.unhat.inj heq).symm
@[simp, grind =] theorem hatCount_pureUnhat (i j : ι) (k : ℕ) :
    (pureUnhat i k).hatCount j = 0 := by
  rw [hatCount_eq_zero_iff, arms_pureUnhat, Multiset.mem_replicate]; rintro ⟨_, ⟨⟩⟩
@[simp, grind =] theorem netCharge_pureUnhat_self (i : ι) (k : ℕ) :
    (pureUnhat i k).netCharge i = (k : ℤ) := by simp [netCharge_def]
theorem netCharge_pureUnhat_of_ne {i j : ι} (h : i ≠ j) (k : ℕ) :
    (pureUnhat i k).netCharge j = 0 := by simp [netCharge_def, unhatCount_pureUnhat_of_ne h]
@[simp, grind =] theorem hatCount_pureHat_self (i : ι) (k : ℕ) :
    (pureHat i k).hatCount i = k := by
  classical rw [hatCount_eq_count, arms_pureHat, Multiset.count_replicate_self]
theorem hatCount_pureHat_of_ne {i j : ι} (h : i ≠ j) (k : ℕ) :
    (pureHat i k).hatCount j = 0 := by
  rw [hatCount_eq_zero_iff, arms_pureHat, Multiset.mem_replicate]
  rintro ⟨_, heq⟩; exact h (CohesiveEnd.hat.inj heq).symm
@[simp, grind =] theorem unhatCount_pureHat (i j : ι) (k : ℕ) :
    (pureHat i k).unhatCount j = 0 := by
  rw [unhatCount_eq_zero_iff, arms_pureHat, Multiset.mem_replicate]; rintro ⟨_, ⟨⟩⟩
@[simp, grind =] theorem netCharge_pureHat_self (i : ι) (k : ℕ) :
    (pureHat i k).netCharge i = -(k : ℤ) := by simp [netCharge_def]
theorem netCharge_pureHat_of_ne {i j : ι} (h : i ≠ j) (k : ℕ) :
    (pureHat i k).netCharge j = 0 := by simp [netCharge_def, hatCount_pureHat_of_ne h]

/-- Equality characterization for two pure unhatted tiles across arbitrary bond-edge types. -/
theorem pureUnhat_eq_pureUnhat_iff {i₁ i₂ : ι} {k₁ k₂ : ℕ} :
    pureUnhat i₁ k₁ = pureUnhat i₂ k₂ ↔ (k₁ = 0 ∧ k₂ = 0) ∨ (i₁ = i₂ ∧ k₁ = k₂) := by
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · refine ⟨fun h ↦ .inr ⟨rfl, ?_⟩, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl⟩
    simpa only [armCount_pureUnhat] using congrArg armCount h
  · refine ⟨fun h ↦ .inl ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · simpa [unhatCount_pureUnhat_of_ne hne.symm] using congrArg (fun t ↦ t.unhatCount i₁) h
    · simpa [unhatCount_pureUnhat_of_ne hne] using (congrArg (fun t ↦ t.unhatCount i₂) h).symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨h, -⟩; exacts [rfl, absurd h hne]

@[simp, grind =] theorem pureUnhat_inj {i : ι} {k₁ k₂ : ℕ} :
    pureUnhat i k₁ = pureUnhat i k₂ ↔ k₁ = k₂ := by
  rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂ <;> simp [pureUnhat_eq_pureUnhat_iff]

/-- Equality characterization for two pure hatted tiles across arbitrary bond-edge types. -/
theorem pureHat_eq_pureHat_iff {i₁ i₂ : ι} {k₁ k₂ : ℕ} :
    pureHat i₁ k₁ = pureHat i₂ k₂ ↔ (k₁ = 0 ∧ k₂ = 0) ∨ (i₁ = i₂ ∧ k₁ = k₂) := by
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · refine ⟨fun h ↦ .inr ⟨rfl, ?_⟩, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl⟩
    simpa only [armCount_pureHat] using congrArg armCount h
  · refine ⟨fun h ↦ .inl ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · simpa [hatCount_pureHat_of_ne hne.symm] using congrArg (fun t ↦ t.hatCount i₁) h
    · simpa [hatCount_pureHat_of_ne hne] using (congrArg (fun t ↦ t.hatCount i₂) h).symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨h, -⟩; exacts [rfl, absurd h hne]

@[simp, grind =] theorem pureHat_inj {i : ι} {k₁ k₂ : ℕ} :
    pureHat i k₁ = pureHat i k₂ ↔ k₁ = k₂ := by
  rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂ <;> simp [pureHat_eq_pureHat_iff]

/-- A pure unhatted tile and a pure hatted tile are distinct whenever either has positive arms. -/
theorem pureUnhat_ne_pureHat {i₁ i₂ : ι} {k₁ k₂ : ℕ} (h : 0 < k₁ ∨ 0 < k₂) :
    pureUnhat i₁ k₁ ≠ pureHat i₂ k₂ := by
  intro heq
  rcases h with hk₁ | hk₂
  · have hc := congrArg (fun t ↦ t.unhatCount i₁) heq
    rw [unhatCount_pureUnhat_self, unhatCount_pureHat] at hc; omega
  · have hc := congrArg (fun t ↦ t.hatCount i₂) heq
    rw [hatCount_pureUnhat, hatCount_pureHat_self] at hc; omega

/-- Predicate stating that tile `t` never carries both $a_i$ and $\hat{a}_i$ for the same `i`. -/
def IsPurePolarity (t : Tile ι) : Prop := ∀ i : ι, t.unhatCount i = 0 ∨ t.hatCount i = 0

@[grind =] theorem isPurePolarity_iff (t : Tile ι) :
    t.IsPurePolarity ↔ ∀ i : ι, t.unhatCount i = 0 ∨ t.hatCount i = 0 := Iff.rfl
theorem isPurePolarity_def (t : Tile ι) :
    t.IsPurePolarity ↔ ∀ i : ι, t.unhatCount i = 0 ∨ t.hatCount i = 0 := Iff.rfl
@[simp] theorem isPurePolarity_pureUnhat (i : ι) (k : ℕ) : (pureUnhat i k).IsPurePolarity :=
  fun j ↦ .inr (hatCount_pureUnhat i j k)
@[simp] theorem isPurePolarity_pureHat (i : ι) (k : ℕ) : (pureHat i k).IsPurePolarity :=
  fun j ↦ .inl (unhatCount_pureHat i j k)

end Tile

/-- A set `P` of distinct tile types is a *pot* if every cohesive-end appearing on any tile in `P`
has its complementary cohesive-end appearing on some tile in `P`. -/
def IsPot {ι : Type w} (P : Set (Tile ι)) : Prop :=
  ∀ t ∈ P, ∀ c ∈ t.arms, ∃ t' ∈ P, c.complement ∈ t'.arms

theorem isPot_def {ι : Type w} (P : Set (Tile ι)) :
    IsPot P ↔ ∀ t ∈ P, ∀ c ∈ t.arms, ∃ t' ∈ P, c.complement ∈ t'.arms := Iff.rfl
@[simp] theorem isPot_empty (ι : Type w) : IsPot (∅ : Set (Tile ι)) := by simp [IsPot]

/-! ### Directed-Edge Multigraph Constructor and Assembly Designs -/

section DirectedEdges

variable {V : Type u} {E : Type v}

/-- Construct a multigraph on `Set.univ : Set V` and `Set.univ : Set E` from explicit source and
target endpoint maps `src tgt : E → V`, retaining parallel edges and loops. -/
@[expose]
def ofDirectedEdges (src tgt : E → V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = src e ∧ y = tgt e) ∨ (x = tgt e ∧ y = src e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨src e, tgt e, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp, grind =] theorem vertexSet_ofDirectedEdges (src tgt : E → V) :
    V(ofDirectedEdges src tgt) = Set.univ := (rfl)
@[simp, grind =] theorem edgeSet_ofDirectedEdges (src tgt : E → V) :
    E(ofDirectedEdges src tgt) = Set.univ := (rfl)
@[simp, grind =] theorem ofDirectedEdges_isLink (src tgt : E → V) (e : E) (x y : V) :
    (ofDirectedEdges src tgt).IsLink e x y ↔
      (x = src e ∧ y = tgt e) ∨ (x = tgt e ∧ y = src e) := Iff.rfl
@[simp, grind =] theorem ofDirectedEdges_inc_iff (src tgt : E → V) (e : E) (x : V) :
    (ofDirectedEdges src tgt).Inc e x ↔ x = src e ∨ x = tgt e := by
  simp only [Inc, ofDirectedEdges_isLink]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hx, _⟩ ↦ .inl hx) (fun ⟨hx, _⟩ ↦ .inr hx),
    fun h ↦ h.elim (fun hx ↦ ⟨tgt e, .inl ⟨hx, rfl⟩⟩) (fun hx ↦ ⟨src e, .inr ⟨hx, rfl⟩⟩)⟩
@[simp, grind =] theorem ofDirectedEdges_isLoopAt_iff (src tgt : E → V) (e : E) (x : V) :
    (ofDirectedEdges src tgt).IsLoopAt e x ↔ x = src e ∧ x = tgt e := by
  rw [← isLink_self_iff, ofDirectedEdges_isLink]; tauto

/-- `ofDirectedEdges src tgt` is loopless if and only if `src e ≠ tgt e` for every edge `e`. -/
@[simp, grind =] theorem loopless_ofDirectedEdges_iff (src tgt : E → V) :
    (ofDirectedEdges src tgt).Loopless ↔ ∀ e : E, src e ≠ tgt e := by
  rw [Graph.loopless_iff]; simp only [ofDirectedEdges_isLoopAt_iff, not_and]
  exact ⟨fun h e hst ↦ h e (src e) rfl hst, fun h e x hxs hxt ↦ h e (hxs.symm.trans hxt)⟩

/-- Canonical orientation of `ofDirectedEdges src tgt` with `tail e = src e` and
`head e = tgt e`. -/
@[expose]
def ofDirectedEdgesOrientation (src tgt : E → V) : (ofDirectedEdges src tgt).Orientation where
  tail e := ⟨src e.1, trivial⟩
  head e := ⟨tgt e.1, trivial⟩
  isLink _ := .inl ⟨rfl, rfl⟩

@[simp, grind =] theorem ofDirectedEdgesOrientation_tail (src tgt : E → V)
    (e : E(ofDirectedEdges src tgt)) :
    (ofDirectedEdgesOrientation src tgt).tail e = ⟨src e.1, trivial⟩ := (rfl)
@[simp, grind =] theorem ofDirectedEdgesOrientation_head (src tgt : E → V)
    (e : E(ofDirectedEdges src tgt)) :
    (ofDirectedEdgesOrientation src tgt).head e = ⟨tgt e.1, trivial⟩ := (rfl)

end DirectedEdges

/-- An assembly design $\lambda$ on a multigraph `G` over bond-edge types `ι`: an orientation of
every actual edge of `G` (away from the unhatted cohesive-end and toward the hatted cohesive-end)
together with a bond-edge type assignment `E(G) → ι`. -/
@[ext]
structure AssemblyDesign {α : Type u} {β : Type v} (G : Graph α β) (ι : Type w) where
  /-- Edge orientation pointing from the unhatted cohesive-end to the hatted cohesive-end. -/
  orientation : G.Orientation
  /-- Bond-edge type assigned to each actual edge of `G`. -/
  bondType : E(G) → ι

namespace AssemblyDesign

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {ι : Type w}
variable {G : Graph α β} {H : Graph α' β'}

/-- Tile $t_v = \lambda(v)$ associated to vertex `v : V(G)` by an assembly design `d`: when
`E(G).Finite`, its arms consist of `.unhat (d.bondType e)` for each outgoing edge `e` with
`d.orientation.tail e = v` plus `.hat (d.bondType e)` for each incoming edge `e` with
`d.orientation.head e = v` (and `0` if `E(G)` is infinite). -/
noncomputable def tileAt (d : AssemblyDesign G ι) (v : V(G)) : Tile ι := by
  classical
  exact if hE : E(G).Finite then
    let _ : Finite E(G) := hE.to_subtype
    ⟨(Set.toFinite {e : E(G) | d.orientation.tail e = v}).toFinset.val.map
        (fun e ↦ CohesiveEnd.unhat (d.bondType e)) +
      (Set.toFinite {e : E(G) | d.orientation.head e = v}).toFinset.val.map
        (fun e ↦ CohesiveEnd.hat (d.bondType e))⟩
  else ⟨0⟩

/-- Explicit finset decomposition of `(d.tileAt v).arms` on a finite-edge multigraph into outgoing
unhatted cohesive-ends and incoming hatted cohesive-ends. -/
theorem arms_tileAt_eq_filter (d : AssemblyDesign G ι) [Fintype E(G)] [DecidableEq V(G)]
    (v : V(G)) :
    (d.tileAt v).arms =
      (Finset.univ.filter fun e : E(G) ↦ d.orientation.tail e = v).val.map
          (fun e ↦ CohesiveEnd.unhat (d.bondType e)) +
        (Finset.univ.filter fun e : E(G) ↦ d.orientation.head e = v).val.map
          (fun e ↦ CohesiveEnd.hat (d.bondType e)) := by
  have hE : E(G).Finite := Set.toFinite E(G)
  unfold tileAt; rw [dite_eq_left_of_eq_true (eq_true hE)]
  have hOut : (Set.toFinite {e : E(G) | d.orientation.tail e = v}).toFinset =
      Finset.univ.filter fun e : E(G) ↦ d.orientation.tail e = v := by ext e; simp
  have hIn : (Set.toFinite {e : E(G) | d.orientation.head e = v}).toFinset =
      Finset.univ.filter fun e : E(G) ↦ d.orientation.head e = v := by ext e; simp
  rw [hOut, hIn]

/-- On a finite-edge multigraph, `(d.tileAt v).unhatCount i` counts outgoing edges from `v` of
bond-edge type `i`. -/
@[simp] theorem unhatCount_tileAt (d : AssemblyDesign G ι) (hE : E(G).Finite) (v : V(G)) (i : ι) :
    (d.tileAt v).unhatCount i =
      {e : E(G) | d.orientation.tail e = v ∧ d.bondType e = i}.ncard := by
  classical
  let _ : Fintype E(G) := hE.fintype
  have h0 : Multiset.count (.unhat i)
      ((Finset.univ.filter fun e ↦ d.orientation.head e = v).val.map
        fun e ↦ CohesiveEnd.hat (d.bondType e)) = 0 := Multiset.count_eq_zero.mpr (by simp)
  rw [Tile.unhatCount_eq_count, arms_tileAt_eq_filter, Multiset.count_add, h0, add_zero,
    Multiset.count_map]
  simp only [CohesiveEnd.unhat.injEq, ← Finset.filter_val, Finset.filter_filter, ← Finset.card_def]
  rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext e; simp [eq_comm])

/-- On a finite-edge multigraph, `(d.tileAt v).hatCount i` counts incoming edges into `v` of
bond-edge type `i`. -/
@[simp] theorem hatCount_tileAt (d : AssemblyDesign G ι) (hE : E(G).Finite) (v : V(G)) (i : ι) :
    (d.tileAt v).hatCount i =
      {e : E(G) | d.orientation.head e = v ∧ d.bondType e = i}.ncard := by
  classical
  let _ : Fintype E(G) := hE.fintype
  have h0 : Multiset.count (.hat i)
      ((Finset.univ.filter fun e ↦ d.orientation.tail e = v).val.map
        fun e ↦ CohesiveEnd.unhat (d.bondType e)) = 0 := Multiset.count_eq_zero.mpr (by simp)
  rw [Tile.hatCount_eq_count, arms_tileAt_eq_filter, Multiset.count_add, h0, zero_add,
    Multiset.count_map]
  simp only [CohesiveEnd.hat.injEq, ← Finset.filter_val, Finset.filter_filter, ← Finset.card_def]
  rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext e; simp [eq_comm])

/-- On a finite-edge multigraph, `(d.tileAt v).armCount` equals `G.degree v.1`. -/
@[simp] theorem armCount_tileAt (d : AssemblyDesign G ι) (hE : E(G).Finite) (v : V(G)) :
    (d.tileAt v).armCount = G.degree v.1 := by
  classical
  let _ : Fintype E(G) := hE.fintype
  rw [Tile.armCount_def, arms_tileAt_eq_filter, Multiset.card_add, Multiset.card_map,
    Multiset.card_map, ← Finset.card_def, ← Finset.card_def, ← d.orientation.outdegree_def,
    ← d.orientation.indegree_def, add_comm, d.orientation.indegree_add_outdegree_eq_degree]

/-- The assembling pot $P_\lambda(G)$ of a finite-vertex multigraph `G` under assembly design `d`:
the multiset of tiles `d.tileAt v` across all actual vertices `v : V(G)` (and `0` if `V(G)` is
infinite). -/
noncomputable def assemblingPot (d : AssemblyDesign G ι) : Multiset (Tile ι) := by
  classical
  exact if hV : V(G).Finite then
    let _ : Finite V(G) := hV.to_subtype
    (Set.toFinite (Set.univ : Set V(G))).toFinset.val.map d.tileAt
  else 0

private theorem assemblingPot_eq_univ [Fintype V(G)] (d : AssemblyDesign G ι) :
    d.assemblingPot = (Finset.univ : Finset V(G)).val.map d.tileAt := by
  have hV : V(G).Finite := Set.toFinite V(G)
  unfold assemblingPot; rw [dite_eq_left_of_eq_true (eq_true hV)]
  have huniv : (Set.toFinite (Set.univ : Set V(G))).toFinset = (Finset.univ : Finset V(G)) := by
    ext v; simp
  rw [huniv]

@[simp] theorem card_assemblingPot (d : AssemblyDesign G ι) (hV : V(G).Finite) :
    d.assemblingPot.card = V(G).ncard := by
  classical
  let _ : Fintype V(G) := hV.fintype
  rw [assemblingPot_eq_univ, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

@[simp] theorem mem_assemblingPot_iff (d : AssemblyDesign G ι) (hV : V(G).Finite) (t : Tile ι) :
    t ∈ d.assemblingPot ↔ ∃ v : V(G), d.tileAt v = t := by
  classical
  let _ : Fintype V(G) := hV.fintype
  rw [assemblingPot_eq_univ, Multiset.mem_map]; simp

/-- Number $R_t$ of actual vertices `v : V(G)` assigned tile `t` by assembly design `d`. -/
noncomputable def tileCount (d : AssemblyDesign G ι) (t : Tile ι) : ℕ :=
  {v : V(G) | d.tileAt v = t}.ncard

theorem tileCount_def (d : AssemblyDesign G ι) (t : Tile ι) :
    d.tileCount t = {v : V(G) | d.tileAt v = t}.ncard := (rfl)

/-- Transport an assembly design along a multigraph isomorphism `φ : G.Iso H`. -/
def mapIso (d : AssemblyDesign G ι) (φ : G.Iso H) : AssemblyDesign H ι where
  orientation :=
    { tail e := φ.vertexEquiv (d.orientation.tail (φ.edgeEquiv.symm e))
      head e := φ.vertexEquiv (d.orientation.head (φ.edgeEquiv.symm e))
      isLink e := by
        have hl := d.orientation.isLink (φ.edgeEquiv.symm e)
        rwa [← φ.map_isLink_iff, Equiv.apply_symm_apply] at hl }
  bondType e := d.bondType (φ.edgeEquiv.symm e)

@[simp] theorem tileAt_mapIso (d : AssemblyDesign G ι) (φ : G.Iso H) (hE : E(G).Finite)
    (w : V(H)) : (d.mapIso φ).tileAt w = d.tileAt (φ.vertexEquiv.symm w) := by
  have _ : Finite E(G) := hE.to_subtype
  have hEH : E(H).Finite := Set.finite_coe_iff.mp (Finite.of_equiv E(G) φ.edgeEquiv)
  apply Tile.ext_of_counts <;> intro i
  · rw [unhatCount_tileAt _ hEH, unhatCount_tileAt _ hE]
    refine Set.ncard_congr (fun e _ ↦ φ.edgeEquiv.symm e)
      (fun _ ⟨ht, hb⟩ ↦ ⟨φ.vertexEquiv.symm_apply_eq.mpr ht.symm |>.symm, hb⟩)
      (fun _ _ _ _ h ↦ φ.edgeEquiv.symm.injective h) fun e ⟨ht, hb⟩ ↦
      ⟨φ.edgeEquiv e, ⟨by simp [mapIso, ht], by simp [mapIso, hb]⟩, φ.edgeEquiv.symm_apply_apply e⟩
  · rw [hatCount_tileAt _ hEH, hatCount_tileAt _ hE]
    refine Set.ncard_congr (fun e _ ↦ φ.edgeEquiv.symm e)
      (fun _ ⟨hh, hb⟩ ↦ ⟨φ.vertexEquiv.symm_apply_eq.mpr hh.symm |>.symm, hb⟩)
      (fun _ _ _ _ h ↦ φ.edgeEquiv.symm.injective h) fun e ⟨hh, hb⟩ ↦
      ⟨φ.edgeEquiv e, ⟨by simp [mapIso, hh], by simp [mapIso, hb]⟩, φ.edgeEquiv.symm_apply_apply e⟩

@[simp] theorem tileCount_mapIso (d : AssemblyDesign G ι) (φ : G.Iso H) (hE : E(G).Finite)
    (t : Tile ι) : (d.mapIso φ).tileCount t = d.tileCount t := by
  rw [tileCount_def, tileCount_def]
  refine Set.ncard_congr (fun w _ ↦ φ.vertexEquiv.symm w)
    (fun _ hw ↦ by simpa only [Set.mem_ofPred_eq, tileAt_mapIso d φ hE] using hw)
    (fun _ _ _ _ h ↦ φ.vertexEquiv.symm.injective h) fun v hv ↦
    ⟨φ.vertexEquiv v,
      by simpa only [Set.mem_ofPred_eq, tileAt_mapIso d φ hE, φ.vertexEquiv.symm_apply_apply]
        using hv,
      φ.vertexEquiv.symm_apply_apply v⟩

/-- Restrict an assembly design on `G` to a closed subgraph `K ≤c G`. -/
def restrictClosed {K : Graph α β} (d : AssemblyDesign G ι) (hKG : K ≤c G) :
    AssemblyDesign K ι where
  orientation :=
    { tail e := ⟨(d.orientation.tail ⟨e.1, hKG.le.edgeSet_mono e.2⟩).1, by
        obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.2
        rcases (d.orientation.isLink ⟨e.1, hKG.le.edgeSet_mono e.2⟩).eq_and_eq_or_eq_and_eq
          (hxy.mono hKG.le) with ⟨hx, _⟩ | ⟨hx, _⟩
        exacts [hx ▸ hxy.left_mem, hx ▸ hxy.right_mem]⟩
      head e := ⟨(d.orientation.head ⟨e.1, hKG.le.edgeSet_mono e.2⟩).1, by
        obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.2
        rcases (d.orientation.isLink ⟨e.1, hKG.le.edgeSet_mono e.2⟩).eq_and_eq_or_eq_and_eq
          (hxy.mono hKG.le) with ⟨_, hy⟩ | ⟨_, hy⟩
        exacts [hy ▸ hxy.right_mem, hy ▸ hxy.left_mem]⟩
      isLink e := by
        obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.2
        rcases (d.orientation.isLink ⟨e.1, hKG.le.edgeSet_mono e.2⟩).eq_and_eq_or_eq_and_eq
          (hxy.mono hKG.le) with ⟨hx, hy⟩ | ⟨hx, hy⟩
        exacts [by simpa [hx, hy] using hxy, by simpa [hx, hy] using hxy.symm] }
  bondType e := d.bondType ⟨e.1, hKG.le.edgeSet_mono e.2⟩

@[simp] theorem tileAt_restrictClosed {K : Graph α β} (d : AssemblyDesign G ι) (hKG : K ≤c G)
    (hE : E(G).Finite) (v : V(K)) :
    (d.restrictClosed hKG).tileAt v = d.tileAt ⟨v.1, hKG.le.vertexSet_mono v.2⟩ := by
  have hEK : E(K).Finite := hE.subset hKG.le.edgeSet_mono
  apply Tile.ext_of_counts <;> intro i
  · rw [unhatCount_tileAt _ hEK, unhatCount_tileAt _ hE]
    exact Set.ncard_congr (fun e _ ↦ ⟨e.1, hKG.le.edgeSet_mono e.2⟩)
      (fun e ⟨ht, hb⟩ ↦
        ⟨Subtype.ext (show (d.orientation.tail ⟨e.1, _⟩).1 = v.1 from Subtype.ext_iff.mp ht), hb⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) fun e ⟨ht, hb⟩ ↦
      have hv_eq : (d.orientation.tail e).1 = v.1 := Subtype.ext_iff.mp ht
      ⟨⟨e.1, hKG.closed (hv_eq ▸ d.orientation.tail_inc e) v.2⟩, ⟨Subtype.ext hv_eq, hb⟩,
        Subtype.ext rfl⟩
  · rw [hatCount_tileAt _ hEK, hatCount_tileAt _ hE]
    exact Set.ncard_congr (fun e _ ↦ ⟨e.1, hKG.le.edgeSet_mono e.2⟩)
      (fun e ⟨hh, hb⟩ ↦
        ⟨Subtype.ext (show (d.orientation.head ⟨e.1, _⟩).1 = v.1 from Subtype.ext_iff.mp hh), hb⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) fun e ⟨hh, hb⟩ ↦
      have hv_eq : (d.orientation.head e).1 = v.1 := Subtype.ext_iff.mp hh
      ⟨⟨e.1, hKG.closed (hv_eq ▸ d.orientation.head_inc e) v.2⟩, ⟨Subtype.ext hv_eq, hb⟩,
        Subtype.ext rfl⟩

end AssemblyDesign

end Papers.arxiv_2310_04398
