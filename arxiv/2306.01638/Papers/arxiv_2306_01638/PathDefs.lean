module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset

/-!
# Path, Adjustment, IDA, and Earliest-Path Definitions (`arXiv:2306.01638v1`)

Formalizes paths, PDAG d-separation (Supplement Definition A.1), possibly causal and
b-possibly causal paths (Supplement Definition B.1), the generalized and b-adjustment criteria
(Corollary 2), local and joint IDA parent-set multisets (Supplement Algorithms B.1–B.2),
earlier/earliest paths (Definition 5), fully shielded edges (Section 4.1), and Meek-1-initial /
path-forced cross-tier edges.

## Main declarations

- `IsSimplePath`, `IsUndirectedPath`, `IsDirectedPath`, `IsUnshieldedPath`, `IsProperPath`
- `IsPDAGDConnecting`, `IsPossiblyCausal`, `IsBPossiblyCausal`
- `IsGeneralizedAdjustmentSet`, `IsBAdjustmentSet`
- `orientInto`, `arcParentFinset`, `validDags`, `localIdaParentSets`, `validParentSets`,
  `compMoralDags`, `jointIdaParentSets`, `validJointParentSets`
- `IsEarlierPath`, `IsEarliestPath`, `IsFullyShieldedEdge`, `IsForcedByTieredPath`,
  `IsMeek1InitialCrossTier`

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 3.2–3.3 (`\label{sec:adjust}`, Corollary 2, Corollary 3)
- Section 4 (`\label{sec:character}`, Definition 5, fully shielded edges)
- Supplement Sections A–B (Terminology, Definition A.1, Definition B.1, Algorithms B.1–B.2)

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

section PathsAndAdjustment
variable {V : Type*}

/-- A simple path `π = ⟨V₀, ..., V_{K-1}⟩` in `G.underlyingGraph` (distinct vertices, consecutive
vertices adjacent). -/
def IsSimplePath (G : MixedGraph V) (π : List V) : Prop :=
  π ≠ [] ∧ π.Nodup ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
    G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 1]'hi)

/-- Definitional unfolding of `IsSimplePath`. -/
lemma isSimplePath_def (G : MixedGraph V) (π : List V) :
    IsSimplePath G π = (π ≠ [] ∧ π.Nodup ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
      G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 1]'hi)) := by
  with_unfolding_all rfl

/-- Characterization of `IsSimplePath`. -/
@[simp, grind =] theorem isSimplePath_iff {G : MixedGraph V} {π : List V} :
    IsSimplePath G π ↔ π ≠ [] ∧ π.Nodup ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
      G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 1]'hi) := by
  rw [isSimplePath_def]

/-- An undirected simple path in `G` (every step lies in `G.digon`). -/
def IsUndirectedPath (G : MixedGraph V) (π : List V) : Prop :=
  IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
    G.digon.Adj (π[i]'(by omega)) (π[i + 1]'hi)

/-- Characterization of `IsUndirectedPath`. -/
@[simp, grind =] theorem isUndirectedPath_iff {G : MixedGraph V} {π : List V} :
    IsUndirectedPath G π ↔ IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
      G.digon.Adj (π[i]'(by omega)) (π[i + 1]'hi) := by
  with_unfolding_all exact Iff.rfl

/-- A directed simple path in `G` (every step lies in `G.arc`). -/
def IsDirectedPath (G : MixedGraph V) (π : List V) : Prop :=
  IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
    G.arc (π[i]'(by omega)) (π[i + 1]'hi)

/-- Characterization of `IsDirectedPath`. -/
@[simp, grind =] theorem isDirectedPath_iff {G : MixedGraph V} {π : List V} :
    IsDirectedPath G π ↔ IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length,
      G.arc (π[i]'(by omega)) (π[i + 1]'hi) := by
  with_unfolding_all exact Iff.rfl

/-- A path is unshielded in `G` iff every triple of consecutive vertices has non-adjacent
endpoints in `G.underlyingGraph`. -/
def IsUnshieldedPath (G : MixedGraph V) (π : List V) : Prop :=
  IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 2 < π.length,
    ¬ G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 2]'hi)

/-- Characterization of `IsUnshieldedPath`. -/
@[simp, grind =] theorem isUnshieldedPath_iff {G : MixedGraph V} {π : List V} :
    IsUnshieldedPath G π ↔ IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 2 < π.length,
      ¬ G.underlyingGraph.Adj (π[i]'(by omega)) (π[i + 2]'hi) := by
  with_unfolding_all exact Iff.rfl

/-- A proper path from `X` to `Y` in `G`: a simple path starting in `X`, ending in `Y`, with no
node other than its start lying in `X`. -/
def IsProperPath (G : MixedGraph V) (X Y : Set V) (π : List V) : Prop :=
  IsSimplePath G π ∧ (∃ x ∈ π.head?, x ∈ X) ∧ (∃ y ∈ π.getLast?, y ∈ Y) ∧
    ∀ i : ℕ, ∀ hi : i < π.length, i ≠ 0 → π[i]'hi ∉ X

/-- Characterization of `IsProperPath`. -/
@[simp, grind =] theorem isProperPath_iff {G : MixedGraph V} {X Y : Set V} {π : List V} :
    IsProperPath G X Y π ↔ IsSimplePath G π ∧ (∃ x ∈ π.head?, x ∈ X) ∧
      (∃ y ∈ π.getLast?, y ∈ Y) ∧ ∀ i : ℕ, ∀ hi : i < π.length, i ≠ 0 → π[i]'hi ∉ X := by
  with_unfolding_all exact Iff.rfl

/-- Supplement Definition A.1: a simple path `π` in a PDAG `G` is d-connecting given `C` iff every
collider along `π` has a directed descendant in `C` and no non-collider along `π` lies in `C`. -/
def IsPDAGDConnecting (G : MixedGraph V) (C : Set V) (π : List V) : Prop :=
  IsSimplePath G π ∧
    (∀ i : ℕ, ∀ hi : i + 2 < π.length,
      (G.arc (π[i]'(by omega)) (π[i + 1]'(by omega)) ∧
        G.arc (π[i + 2]'hi) (π[i + 1]'(by omega))) →
      ∃ c ∈ C, ReflTransGen G.directedDigraph.Adj (π[i + 1]'(by omega)) c) ∧
    (∀ i : ℕ, ∀ hi : i + 2 < π.length,
      ¬ (G.arc (π[i]'(by omega)) (π[i + 1]'(by omega)) ∧
        G.arc (π[i + 2]'hi) (π[i + 1]'(by omega))) →
      π[i + 1]'(by omega) ∉ C) ∧
    (∀ x ∈ π.head?, x ∉ C) ∧ (∀ y ∈ π.getLast?, y ∉ C)

/-- Characterization of `IsPDAGDConnecting`. -/
@[simp, grind =] theorem isPDAGDConnecting_iff {G : MixedGraph V} {C : Set V} {π : List V} :
    IsPDAGDConnecting G C π ↔
      IsSimplePath G π ∧
      (∀ i : ℕ, ∀ hi : i + 2 < π.length,
        (G.arc (π[i]'(by omega)) (π[i + 1]'(by omega)) ∧
          G.arc (π[i + 2]'hi) (π[i + 1]'(by omega))) →
        ∃ c ∈ C, ReflTransGen G.directedDigraph.Adj (π[i + 1]'(by omega)) c) ∧
      (∀ i : ℕ, ∀ hi : i + 2 < π.length,
        ¬ (G.arc (π[i]'(by omega)) (π[i + 1]'(by omega)) ∧
          G.arc (π[i + 2]'hi) (π[i + 1]'(by omega))) →
        π[i + 1]'(by omega) ∉ C) ∧
      (∀ x ∈ π.head?, x ∉ C) ∧ (∀ y ∈ π.getLast?, y ∉ C) := by
  with_unfolding_all exact Iff.rfl

/-- Supplement Section B.2: a simple path `π` is possibly causal in `G` iff no consecutive edge
points backwards (`π[i + 1] → π[i]`). -/
def IsPossiblyCausal (G : MixedGraph V) (π : List V) : Prop :=
  IsSimplePath G π ∧ ∀ i : ℕ, ∀ hi : i + 1 < π.length, ¬ G.arc (π[i + 1]'hi) (π[i]'(by omega))

/-- Characterization of `IsPossiblyCausal`. -/
@[simp, grind =] theorem isPossiblyCausal_iff {G : MixedGraph V} {π : List V} :
    IsPossiblyCausal G π ↔
      IsSimplePath G π ∧
        ∀ i : ℕ, ∀ hi : i + 1 < π.length, ¬ G.arc (π[i + 1]'hi) (π[i]'(by omega)) := by
  with_unfolding_all exact Iff.rfl

/-- Supplement Definition B.1 (Perković et al. 2017): a simple path `π` is b-possibly causal in
`G` iff no edge `π[j] → π[i]` with `i < j` exists in `G`. -/
def IsBPossiblyCausal (G : MixedGraph V) (π : List V) : Prop :=
  IsSimplePath G π ∧
    ∀ (i j : ℕ), ∀ (hij : i < j) (hj : j < π.length),
      ¬ G.arc (π[j]'hj) (π[i]'(Nat.lt_trans hij hj))

/-- Characterization of `IsBPossiblyCausal`. -/
@[simp, grind =] theorem isBPossiblyCausal_iff {G : MixedGraph V} {π : List V} :
    IsBPossiblyCausal G π ↔
      IsSimplePath G π ∧
        ∀ (i j : ℕ), ∀ (hij : i < j) (hj : j < π.length),
          ¬ G.arc (π[j]'hj) (π[i]'(Nat.lt_trans hij hj)) := by
  with_unfolding_all exact Iff.rfl

/-- Forbidden possible-descendant set relative to `(X, Y)` for the generalized adjustment criterion:
nodes `d` reachable along a possibly causal path from some node `π[i]` (`i ≠ 0`) on a proper
possibly causal path `π` from `X` to `Y`. -/
def possiblyCausalForb (G : MixedGraph V) (X Y : Set V) : Set V :=
  {d : V | ∃ π : List V, IsProperPath G X Y π ∧ IsPossiblyCausal G π ∧
    ∃ i : ℕ, ∃ hi : i < π.length, i ≠ 0 ∧
      ∃ σ : List V, IsPossiblyCausal G σ ∧ σ.head? = some (π[i]'hi) ∧ σ.getLast? = some d}

/-- Forbidden b-possible-descendant set relative to `(X, Y)` for the b-adjustment criterion:
nodes `d` reachable along a b-possibly causal path from some node `π[i]` (`i ≠ 0`) on a proper
b-possibly causal path `π` from `X` to `Y`. -/
def bPossiblyCausalForb (G : MixedGraph V) (X Y : Set V) : Set V :=
  {d : V | ∃ π : List V, IsProperPath G X Y π ∧ IsBPossiblyCausal G π ∧
    ∃ i : ℕ, ∃ hi : i < π.length, i ≠ 0 ∧
      ∃ σ : List V, IsBPossiblyCausal G σ ∧ σ.head? = some (π[i]'hi) ∧ σ.getLast? = some d}

/-- Membership characterization of `possiblyCausalForb`. -/
@[simp, grind =] theorem mem_possiblyCausalForb_iff {G : MixedGraph V} {X Y : Set V} {d : V} :
    d ∈ possiblyCausalForb G X Y ↔
      ∃ π : List V, IsProperPath G X Y π ∧ IsPossiblyCausal G π ∧
        ∃ i : ℕ, ∃ hi : i < π.length, i ≠ 0 ∧
          ∃ σ : List V, IsPossiblyCausal G σ ∧
            σ.head? = some (π[i]'hi) ∧ σ.getLast? = some d := by
  with_unfolding_all exact Iff.rfl

/-- Membership characterization of `bPossiblyCausalForb`. -/
@[simp, grind =] theorem mem_bPossiblyCausalForb_iff {G : MixedGraph V} {X Y : Set V} {d : V} :
    d ∈ bPossiblyCausalForb G X Y ↔
      ∃ π : List V, IsProperPath G X Y π ∧ IsBPossiblyCausal G π ∧
        ∃ i : ℕ, ∃ hi : i < π.length, i ≠ 0 ∧
          ∃ σ : List V, IsBPossiblyCausal G σ ∧
            σ.head? = some (π[i]'hi) ∧ σ.getLast? = some d := by
  with_unfolding_all exact Iff.rfl

/-- Perković et al. (2018) generalized adjustment criterion relative to `(X, Y)` in `G`:
amenability via proper possibly causal paths, disjointness from `possiblyCausalForb`, and
blocking of all proper non-possibly-causal paths given `Z`. -/
def IsGeneralizedAdjustmentSet (G : MixedGraph V) (X Y Z : Set V) : Prop :=
  (∀ π : List V, IsProperPath G X Y π → IsPossiblyCausal G π →
    ∀ h : 1 < π.length, G.arc (π[0]'(by omega)) (π[1]'h)) ∧
  Disjoint Z (possiblyCausalForb G X Y) ∧
  (∀ π : List V, IsProperPath G X Y π → ¬ IsPossiblyCausal G π → ¬ IsPDAGDConnecting G Z π)

/-- Perković et al. (2017) b-adjustment criterion relative to `(X, Y)` in `G`. -/
def IsBAdjustmentSet (G : MixedGraph V) (X Y Z : Set V) : Prop :=
  (∀ π : List V, IsProperPath G X Y π → IsBPossiblyCausal G π →
    ∀ h : 1 < π.length, G.arc (π[0]'(by omega)) (π[1]'h)) ∧
  Disjoint Z (bPossiblyCausalForb G X Y) ∧
  (∀ π : List V, IsProperPath G X Y π → ¬ IsBPossiblyCausal G π → ¬ IsPDAGDConnecting G Z π)

/-- Characterization of `IsGeneralizedAdjustmentSet`. -/
@[simp, grind =] theorem isGeneralizedAdjustmentSet_iff {G : MixedGraph V} {X Y Z : Set V} :
    IsGeneralizedAdjustmentSet G X Y Z ↔
      (∀ π : List V, IsProperPath G X Y π → IsPossiblyCausal G π →
        ∀ h : 1 < π.length, G.arc (π[0]'(by omega)) (π[1]'h)) ∧
      Disjoint Z (possiblyCausalForb G X Y) ∧
      (∀ π : List V, IsProperPath G X Y π → ¬ IsPossiblyCausal G π →
        ¬ IsPDAGDConnecting G Z π) := by
  with_unfolding_all exact Iff.rfl

/-- Characterization of `IsBAdjustmentSet`. -/
@[simp, grind =] theorem isBAdjustmentSet_iff {G : MixedGraph V} {X Y Z : Set V} :
    IsBAdjustmentSet G X Y Z ↔
      (∀ π : List V, IsProperPath G X Y π → IsBPossiblyCausal G π →
        ∀ h : 1 < π.length, G.arc (π[0]'(by omega)) (π[1]'h)) ∧
      Disjoint Z (bPossiblyCausalForb G X Y) ∧
      (∀ π : List V, IsProperPath G X Y π → ¬ IsBPossiblyCausal G π →
        ¬ IsPDAGDConnecting G Z π) := by
  with_unfolding_all exact Iff.rfl

end PathsAndAdjustment

section IDA
variable {V : Type*}

/-- Supplement Section B.3: `G_{S → x}`, obtained from `G` by orienting all undirected neighbors
`z ∈ G.digon.neighborSet x` into `z → x` if `z ∈ S` and `x → z` if `z ∉ S`. -/
def orientInto (G : MixedGraph V) (x : V) (S : Set V) : MixedGraph V where
  digon :=
    ⟨fun u v ↦ G.digon.Adj u v ∧ u ≠ x ∧ v ≠ x,
      ⟨fun _ _ ⟨hd, h1, h2⟩ ↦ ⟨hd.symm, h2, h1⟩⟩,
      ⟨fun a ⟨hd, _⟩ ↦ G.digon.loopless.irrefl a hd⟩⟩
  arc u v := G.arc u v ∨
    (v = x ∧ G.digon.Adj u x ∧ u ∈ S) ∨
    (u = x ∧ G.digon.Adj x v ∧ v ∉ S)
  arc_asymm := by
    rintro u v (huv | ⟨hvx, hdx, huS⟩ | ⟨hux, hdx, hvS⟩)
        (hvu | ⟨hux', hdx', hvuS⟩ | ⟨hvx', hdx', hvvS⟩)
    · exact G.arc_asymm huv hvu
    · subst hux'; exact G.disjoint_digon_arc_symm hdx' huv
    · subst hvx'; exact G.disjoint_digon_arc_symm hdx' huv
    · subst hvx; exact G.disjoint_digon_arc_symm hdx hvu
    · subst hvx; exact hdx.ne hux'
    · subst hvx; exact hvvS huS
    · subst hux; exact G.disjoint_digon_arc_symm hdx hvu
    · subst hux; exact hvS hvuS
    · subst hux; exact hdx.ne hvx'.symm
  disjoint_digon_arc := by
    rintro u v ⟨hd, hux, hvx⟩ (ha | ⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact G.disjoint_digon_arc hd ha
    · exact hvx rfl
    · exact hux rfl

/-- Oriented arcs in `orientInto G x S`. -/
@[simp, grind =] theorem orientInto_arc (G : MixedGraph V) (x : V) (S : Set V) (u v : V) :
    (orientInto G x S).arc u v ↔
      G.arc u v ∨ (v = x ∧ G.digon.Adj u x ∧ u ∈ S) ∨
        (u = x ∧ G.digon.Adj x v ∧ v ∉ S) := by
  with_unfolding_all exact Iff.rfl

/-- Digon adjacency in `orientInto G x S`. -/
@[simp, grind =] theorem orientInto_digon_adj (G : MixedGraph V) (x : V) (S : Set V) (u v : V) :
    (orientInto G x S).digon.Adj u v ↔ G.digon.Adj u v ∧ u ≠ x ∧ v ≠ x := by
  with_unfolding_all exact Iff.rfl

/-- `orientInto G x S` preserves `G.underlyingGraph`. -/
@[simp] theorem orientInto_underlyingGraph (G : MixedGraph V) (x : V) (S : Set V) :
    (orientInto G x S).underlyingGraph = G.underlyingGraph := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, orientInto_digon_adj, orientInto_arc]
  constructor
  · rintro (⟨hd, _⟩ | (ha | ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩) | (ha | ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩))
    exacts [.inl hd, .inr (.inl ha), .inl hd, .inl hd, .inr (.inr ha), .inl hd.symm, .inl hd.symm]
  · rintro (hd | ha | ha)
    · by_cases hv : v = x
      · subst hv
        by_cases huS : u ∈ S
        · exact .inr (.inl (.inr (.inl ⟨rfl, hd, huS⟩)))
        · exact .inr (.inr (.inr (.inr ⟨rfl, hd.symm, huS⟩)))
      · by_cases hu : u = x
        · subst hu
          by_cases hvS : v ∈ S
          · exact .inr (.inr (.inr (.inl ⟨rfl, hd.symm, hvS⟩)))
          · exact .inr (.inl (.inr (.inr ⟨rfl, hd, hvS⟩)))
        · exact .inl ⟨hd, hu, hv⟩
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))

/-- Directed parent set `{p | G.arc p x}` of `x` in `G_d` as a `Finset`. -/
noncomputable def arcParentFinset [Finite V] (G : MixedGraph V) (x : V) : Finset V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun p ↦ G.arc p x

/-- Membership in `arcParentFinset G x`. -/
@[simp] theorem mem_arcParentFinset [Finite V] {G : MixedGraph V} {x p : V} :
    p ∈ arcParentFinset G x ↔ G.arc p x := by
  unfold arcParentFinset
  classical
  simp

/-- Directed parent set `{p | D.Adj p x}` of `x` in a digraph `D` as a `Finset`. -/
noncomputable def dagParentFinset [Finite V] (D : Digraph V) (x : V) : Finset V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun p ↦ D.Adj p x

/-- Membership in `dagParentFinset D x`. -/
@[simp] theorem mem_dagParentFinset [Finite V] {D : Digraph V} {x p : V} :
    p ∈ dagParentFinset D x ↔ D.Adj p x := by
  unfold dagParentFinset
  classical
  simp

/-- Finite set of all consistent DAG extensions `D` of `G` (`G.Represents D`). -/
noncomputable def validDags [Finite V] (G : MixedGraph V) : Finset (Digraph V) :=
  have : Finite (Digraph V) :=
    Finite.of_injective (fun D : Digraph V ↦ D.Adj) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Digraph.mk h
  (Set.toFinite {D : Digraph V | G.Represents D}).toFinset

/-- Membership in `validDags G`. -/
@[simp] theorem mem_validDags [Finite V] {G : MixedGraph V} {D : Digraph V} :
    D ∈ validDags G ↔ G.Represents D := by
  unfold validDags
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Multiset `PA_G(x)` of all valid parent sets of node `x` across consistent DAG extensions of
`G`. -/
noncomputable def validParentSets [Finite V] (G : MixedGraph V) (x : V) : Multiset (Finset V) :=
  (validDags G).val.map fun D ↦ dagParentFinset D x

/-- Membership in `validParentSets G x`. -/
theorem mem_validParentSets_iff [Finite V] {G : MixedGraph V} {x : V} {P : Finset V} :
    P ∈ validParentSets G x ↔ ∃ D : Digraph V, G.Represents D ∧ dagParentFinset D x = P := by
  unfold validParentSets
  simp only [Multiset.mem_map, Finset.mem_val, mem_validDags]

/-- Supplement Algorithm B.1 (`localIdaParentSets`): iterates over `S ⊆ G.digon.neighborFinset x`,
filtering those `S` such that `G_{S → x}` introduces no new v-structure centered at `x`. -/
noncomputable def localIdaParentSets [Finite V] (G : MixedGraph V) (x : V) :
    Multiset (Finset V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ((G.digon.neighborFinset x).powerset.filter fun (S : Finset V) ↦
      ¬ ∃ u v : V, (orientInto G x (S : Set V)).IsVStructure u x v ∧ ¬ G.IsVStructure u x v).val.map
    fun S ↦ arcParentFinset G x ∪ S

/-- Membership in `localIdaParentSets G x`. -/
theorem mem_localIdaParentSets_iff [Finite V] {G : MixedGraph V} {x : V} {P : Finset V} :
    P ∈ localIdaParentSets G x ↔
      ∃ S : Set V, S ⊆ G.digon.neighborSet x ∧
        (¬ ∃ u v : V, (orientInto G x S).IsVStructure u x v ∧ ¬ G.IsVStructure u x v) ∧
        (∀ p : V, p ∈ P ↔ G.arc p x ∨ p ∈ S) := by
  unfold localIdaParentSets
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hS, hno⟩, rfl⟩
    refine ⟨S, fun y hy ↦ (G.digon.mem_neighborFinset x y).mp (hS hy), hno, fun p ↦ ?_⟩
    simp only [Finset.mem_union, mem_arcParentFinset, Finset.mem_coe]
  · rintro ⟨S, hS, hno, hP⟩
    let S' : Finset V := Finset.univ.filter (· ∈ S)
    have hSS' : (S' : Set V) = S := by ext y; simp [S']
    refine ⟨S', ⟨fun y hy ↦ (G.digon.mem_neighborFinset x y).mpr (hS (by simpa [S'] using hy)),
      hSS'.symm ▸ hno⟩, ?_⟩
    ext p
    simp only [Finset.mem_union, mem_arcParentFinset, hP p, Finset.mem_filter,
      Finset.mem_univ, true_and, S']

/-- Undirected connected component vertex subset `{v | G.digon.connectedComponentMk v = c}`. -/
def compVertexSet (G : MixedGraph V) (c : G.digon.ConnectedComponent) : Set V :=
  {v : V | G.digon.connectedComponentMk v = c}

/-- Membership characterization of `compVertexSet`. -/
@[simp] theorem mem_compVertexSet_iff {G : MixedGraph V} {c : G.digon.ConnectedComponent}
    {v : V} : v ∈ compVertexSet G c ↔ G.digon.connectedComponentMk v = c := by
  with_unfolding_all exact Iff.rfl

/-- Finite set of all moral orientations of the undirected connected component `c` of `G.digon`. -/
noncomputable def compMoralDags [Finite V] (G : MixedGraph V)
    (c : G.digon.ConnectedComponent) : Finset (Digraph (compVertexSet G c)) :=
  have : Finite (Digraph (compVertexSet G c)) :=
    Finite.of_injective (fun D ↦ D.Adj) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Digraph.mk h
  (Set.toFinite {D₀ : Digraph (compVertexSet G c) |
    (G.digon.induce (compVertexSet G c)).IsMoralOrientation D₀}).toFinset

/-- Membership in `compMoralDags G c`. -/
@[simp] theorem mem_compMoralDags [Finite V] {G : MixedGraph V}
    {c : G.digon.ConnectedComponent} {D₀ : Digraph (compVertexSet G c)} :
    D₀ ∈ compMoralDags G c ↔ (G.digon.induce (compVertexSet G c)).IsMoralOrientation D₀ := by
  unfold compMoralDags
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Multiset `PA_G(X)` of joint parent-set maps `x ↦ pa_D(x)` on `X : Finset V` over all
consistent DAG extensions of `G`. -/
noncomputable def validJointParentSets [Finite V] (G : MixedGraph V) (X : Finset V) :
    Multiset (X → Finset V) :=
  (validDags G).val.map fun D x ↦ dagParentFinset D x.1

/-- Membership in `validJointParentSets G X`. -/
theorem mem_validJointParentSets_iff [Finite V] {G : MixedGraph V} {X : Finset V}
    {P : X → Finset V} :
    P ∈ validJointParentSets G X ↔
      ∃ D : Digraph V, G.Represents D ∧ (fun x : X ↦ dagParentFinset D x.1) = P := by
  unfold validJointParentSets
  simp only [Multiset.mem_map, Finset.mem_val, mem_validDags]

/-- Multiplicity of `P` in `validJointParentSets G X`. -/
theorem count_validJointParentSets [Finite V] (G : MixedGraph V) (X : Finset V)
    [DecidableEq (X → Finset V)] (P : X → Finset V) :
    (validJointParentSets G X).count P =
      Nat.card {D : Digraph V // G.Represents D ∧ (fun x : X ↦ dagParentFinset D x.1) = P} := by
  unfold validJointParentSets
  classical
  have : Finite (Digraph V) :=
    Finite.of_injective (fun D : Digraph V ↦ D.Adj) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Digraph.mk h
  let _ : Fintype {D : Digraph V // G.Represents D ∧ (fun x : X ↦ dagParentFinset D x.1) = P} :=
    Fintype.ofFinite _
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_subtype ((validDags G).filter fun D ↦ P = fun x : X ↦
    dagParentFinset D x.1) fun D ↦ ?_).symm
  simp [eq_comm]

/-- Set of connected components of `G.digon` intersecting `X`. -/
noncomputable def touchedComponents (G : MixedGraph V) (X : Finset V) :
    Finset G.digon.ConnectedComponent := by
  classical
  exact X.image G.digon.connectedComponentMk

/-- Membership in `touchedComponents G X`. -/
@[simp] theorem mem_touchedComponents {G : MixedGraph V} {X : Finset V}
    {c : G.digon.ConnectedComponent} :
    c ∈ touchedComponents G X ↔ ∃ x ∈ X, G.digon.connectedComponentMk x = c := by
  unfold touchedComponents
  classical
  simp

/-- Finite set of tuples choosing one moral orientation `f c ∈ compMoralDags G c` for each
component `c ∈ touchedComponents G X`. -/
noncomputable def touchedMoralChoices [Finite V] (G : MixedGraph V) (X : Finset V) :
    Finset (∀ c : touchedComponents G X, Digraph (compVertexSet G c.1)) :=
  have : ∀ c : touchedComponents G X, Finite (Digraph (compVertexSet G c.1)) := fun c ↦
    Finite.of_injective (fun D : Digraph (compVertexSet G c.1) ↦ D.Adj)
      fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Digraph.mk h
  (Set.toFinite {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1) |
    ∀ c, f c ∈ compMoralDags G c.1}).toFinset

/-- Membership in `touchedMoralChoices G X`. -/
@[simp] theorem mem_touchedMoralChoices [Finite V] {G : MixedGraph V} {X : Finset V}
    {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1)} :
    f ∈ touchedMoralChoices G X ↔ ∀ c, f c ∈ compMoralDags G c.1 := by
  unfold touchedMoralChoices
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Parent-set map on `X` induced by a choice `f` of moral orientations on `touchedComponents`. -/
noncomputable def jointParentOfChoices [Finite V] (G : MixedGraph V) (X : Finset V)
    (f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1)) (x : X) : Finset V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact arcParentFinset G x.1 ∪ Finset.univ.filter fun p ↦
    ∃ hp : G.digon.connectedComponentMk p = G.digon.connectedComponentMk x.1,
      (f ⟨G.digon.connectedComponentMk x.1,
        mem_touchedComponents.mpr ⟨x.1, x.2, rfl⟩⟩).Adj
        ⟨p, mem_compVertexSet_iff.mpr hp⟩ ⟨x.1, mem_compVertexSet_iff.mpr rfl⟩

/-- Membership in `jointParentOfChoices G X f x`. -/
@[simp] theorem mem_jointParentOfChoices [Finite V] {G : MixedGraph V} {X : Finset V}
    {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1)} {x : X} {p : V} :
    p ∈ jointParentOfChoices G X f x ↔
      G.arc p x.1 ∨
        ∃ hp : G.digon.connectedComponentMk p = G.digon.connectedComponentMk x.1,
          (f ⟨G.digon.connectedComponentMk x.1,
            mem_touchedComponents.mpr ⟨x.1, x.2, rfl⟩⟩).Adj
            ⟨p, mem_compVertexSet_iff.mpr hp⟩ ⟨x.1, mem_compVertexSet_iff.mpr rfl⟩ := by
  unfold jointParentOfChoices
  classical
  simp [Finset.mem_union, mem_arcParentFinset, Finset.mem_filter]

/-- Supplement Algorithm B.2 (`jointIdaParentSets`): semi-local multiset of joint parent-set maps
on `X` formed by combining independent moral orientations over the components of `G.digon`
meeting `X` and adjoining `G_d`-parents. -/
noncomputable def jointIdaParentSets [Finite V] (G : MixedGraph V) (X : Finset V) :
    Multiset (X → Finset V) :=
  (touchedMoralChoices G X).val.map (jointParentOfChoices G X)

/-- Membership in `jointIdaParentSets G X`. -/
theorem mem_jointIdaParentSets_iff [Finite V] {G : MixedGraph V} {X : Finset V}
    {P : X → Finset V} :
    P ∈ jointIdaParentSets G X ↔
      ∃ f ∈ touchedMoralChoices G X, jointParentOfChoices G X f = P := by
  unfold jointIdaParentSets
  simp only [Multiset.mem_map, Finset.mem_val]

/-- Multiplicity of `P` in `jointIdaParentSets G X`. -/
theorem count_jointIdaParentSets [Finite V] (G : MixedGraph V) (X : Finset V)
    [DecidableEq (X → Finset V)] (P : X → Finset V) :
    (jointIdaParentSets G X).count P =
      Nat.card {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1) //
        f ∈ touchedMoralChoices G X ∧ jointParentOfChoices G X f = P} := by
  unfold jointIdaParentSets
  classical
  have : ∀ c : touchedComponents G X, Finite (Digraph (compVertexSet G c.1)) := fun c ↦
    Finite.of_injective (fun D : Digraph (compVertexSet G c.1) ↦ D.Adj)
      fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Digraph.mk h
  let _ : Fintype {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1) //
      f ∈ touchedMoralChoices G X ∧ jointParentOfChoices G X f = P} :=
    Fintype.ofFinite _
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_subtype ((touchedMoralChoices G X).filter fun f ↦
    P = jointParentOfChoices G X f) fun f ↦ ?_).symm
  simp [eq_comm]

end IDA

section PathComparison
variable {V : Type*}

/-- Definition 5: path `π₁` is earlier than `π₂` relative to `τ` iff `π₁` contains a node `v`
strictly preceding every node `w` on `π₂` (`τ v < τ w`). -/
def IsEarlierPath (τ : TieredOrdering V) (π₁ π₂ : List V) : Prop :=
  ∃ v ∈ π₁, ∀ w ∈ π₂, τ v < τ w

/-- Characterization of `IsEarlierPath`. -/
@[simp, grind =] theorem isEarlierPath_iff {τ : TieredOrdering V} {π₁ π₂ : List V} :
    IsEarlierPath τ π₁ π₂ ↔ ∃ v ∈ π₁, ∀ w ∈ π₂, τ v < τ w := by
  with_unfolding_all exact Iff.rfl

/-- Definition 5: `π` is an earliest path in `G` relative to `τ` iff `π` is a simple path in `G`
containing no edge-sharing subpath (`2 ≤ sub.length`) of any earlier simple path `π₁` in `G`. -/
def IsEarliestPath (G : MixedGraph V) (τ : TieredOrdering V) (π : List V) : Prop :=
  IsSimplePath G π ∧ ¬ ∃ π₁ sub : List V,
    IsSimplePath G π₁ ∧ IsEarlierPath τ π₁ π ∧ 2 ≤ sub.length ∧ sub.IsInfix π₁ ∧ sub.IsInfix π

/-- Characterization of `IsEarliestPath`. -/
@[simp, grind =] theorem isEarliestPath_iff {G : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} :
    IsEarliestPath G τ π ↔
      IsSimplePath G π ∧ ¬ ∃ π₁ sub : List V,
        IsSimplePath G π₁ ∧ IsEarlierPath τ π₁ π ∧ 2 ≤ sub.length ∧
          sub.IsInfix π₁ ∧ sub.IsInfix π := by
  with_unfolding_all exact Iff.rfl

/-- Section 4.1: an adjacent pair `u - v` is fully shielded in `G` iff
`adj_G(u) \ {v} = adj_G(v) \ {u}`. -/
def IsFullyShieldedEdge (G : MixedGraph V) (u v : V) : Prop :=
  G.underlyingGraph.Adj u v ∧
    G.underlyingGraph.neighborSet u \ {v} = G.underlyingGraph.neighborSet v \ {u}

/-- Characterization of `IsFullyShieldedEdge`. -/
@[simp, grind =] theorem isFullyShieldedEdge_iff {G : MixedGraph V} {u v : V} :
    IsFullyShieldedEdge G u v ↔
      G.underlyingGraph.Adj u v ∧
        G.underlyingGraph.neighborSet u \ {v} = G.underlyingGraph.neighborSet v \ {u} := by
  with_unfolding_all exact Iff.rfl

/-- Unshielded-path Meek-1 forcing predicate: `u → v` (`C.digon.Adj u v`) is forced by `τ` via an
unshielded simple path `π` in `C.digon` of length `≥ 2` starting with a cross-tier edge
`π[0] → π[1]` and ending with `[u, v]`. -/
def IsForcedByTieredPath (C : MixedGraph V) (τ : TieredOrdering V) (u v : V) : Prop :=
  ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧ 2 ≤ π.length ∧
    (∃ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) ∧
    (∃ h : 2 ≤ π.length, π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v)

/-- Sharp initiality predicate (`README.md#formalization-notes`): `u → v` is a Meek-1-initial
cross-tier edge of
`(C, τ)` iff `C.digon.Adj u v`, `τ u < τ v`, and no unshielded path in `C.digon` of length `≥ 3`
starts cross-tier and ends with `[u, v]`. -/
def IsMeek1InitialCrossTier (C : MixedGraph V) (τ : TieredOrdering V) (u v : V) : Prop :=
  C.digon.Adj u v ∧ τ u < τ v ∧ ¬ ∃ π : List V,
    IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧ 3 ≤ π.length ∧
      (∃ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) ∧
      (∃ h : 2 ≤ π.length, π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v)

/-- Characterization of `IsForcedByTieredPath`. -/
@[simp, grind =] theorem isForcedByTieredPath_iff {C : MixedGraph V} {τ : TieredOrdering V}
    {u v : V} :
    IsForcedByTieredPath C τ u v ↔
      ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧ 2 ≤ π.length ∧
        (∃ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) ∧
        (∃ h : 2 ≤ π.length,
          π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v) := by
  with_unfolding_all exact Iff.rfl

/-- Characterization of `IsMeek1InitialCrossTier`. -/
@[simp, grind =] theorem isMeek1InitialCrossTier_iff {C : MixedGraph V} {τ : TieredOrdering V}
    {u v : V} :
    IsMeek1InitialCrossTier C τ u v ↔
      C.digon.Adj u v ∧ τ u < τ v ∧ ¬ ∃ π : List V,
        IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧ 3 ≤ π.length ∧
          (∃ h : 1 < π.length, τ (π[0]'(by omega)) < τ (π[1]'h)) ∧
          (∃ h : 2 ≤ π.length,
            π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v) := by
  with_unfolding_all exact Iff.rfl

end PathComparison

end Papers.arxiv_2306_01638
