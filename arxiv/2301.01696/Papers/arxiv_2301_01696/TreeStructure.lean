module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Trees for Section 4

This module formalizes the structural definitions and lemmas for trees from Section 4 of
Goldberg and Roth (`arXiv:2301.01696`, `main.tex:794–1008`):

* **Definitions**: `IsTwoPath` (`def:2path`), `IsSource`, `IsRay`, `rayNbrsLen`, `rayNbrs`,
  `degla`, `degl`, `degnl` (`def:ray`), `IsABFork`, `IsFork`, `HasForkNumGe`,
  `UnboundedForkNumber` (`def:fork`), `HasStarNumGe`, `UnboundedStarNumber` (`def:star`),
  `IsHalGadget`, `HasHalNumGe`, `UnboundedHalNumber` (`def:hal_number`),
  `IsStrongHalGadget`, and `IsClosedStrongHalGadget`.
* **Lemma `lem:non-matchsplit-trees` (`lem:ten`)**: `lem_non_matchsplit_trees` — every
  non-matching-splittable class of trees has unbounded fork number, unbounded star number, or
  unbounded `hal`-number.
* **Lemma `lem:theprevone`**: `lem_theprevone` — inside any tree with `2`-paths bounded by `d ≥ 1`,
  a long enough `hal`-gadget of order `d` yields a strong `hal`-gadget of order `1 ≤ d' ≤ d` with
  at least `k` junctions.
* **Corollary `cor:strongHgadget`**: `cor_strongHgadget` — dropping the first and last junction
  yields a *closed* strong `hal`-gadget with at least `k` junctions.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Core Tree Terminology (`def:2path` – `def:hal_number`) -/

section TreeDefs

variable {V : Type*}

/-- **Definition `def:2path`**: a `2`-path of length `a ≥ 1` is a simple path `p` of length `a`
whose endpoints have degree `≠ 2` and all internal vertices have degree `2`. -/
@[expose]
def IsTwoPath (G : SimpleGraph V) [G.LocallyFinite] {u v : V} (a : ℕ) (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.length = a ∧ 1 ≤ a ∧ G.degree u ≠ 2 ∧ G.degree v ≠ 2 ∧
    ∀ i : ℕ, 0 < i → i < a → G.degree (p.getVert i) = 2

/-- **Definition `def:ray`**: a *source* of `G` is a vertex of degree at least `3`. -/
@[expose]
def IsSource (G : SimpleGraph V) [G.LocallyFinite] (s : V) : Prop :=
  3 ≤ G.degree s

theorem IsSource_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    IsSource G s = (3 ≤ G.degree s) := rfl

/-- **Definition `def:ray`**: a *ray* of length `a ≥ 1` with source `s` is a `2`-path from a
source `s` to a leaf `ℓ` (`G.degree ℓ = 1`). -/
@[expose]
def IsRay (G : SimpleGraph V) [G.LocallyFinite] {s ℓ : V} (a : ℕ) (p : G.Walk s ℓ) : Prop :=
  IsTwoPath G a p ∧ IsSource G s ∧ G.degree ℓ = 1

theorem IsRay_def (G : SimpleGraph V) [G.LocallyFinite] {s ℓ : V} (a : ℕ) (p : G.Walk s ℓ) :
    IsRay G a p = (IsTwoPath G a p ∧ IsSource G s ∧ G.degree ℓ = 1) := rfl

/-- Neighbour `w` of `s` is the first step of a ray of length `a` with source `s`. -/
@[expose]
def IsRayNbrLen (G : SimpleGraph V) [G.LocallyFinite] (s w : V) (a : ℕ) : Prop :=
  G.Adj s w ∧ ∃ (ℓ : V) (p : G.Walk s ℓ), IsRay G a p ∧ p.getVert 1 = w

/-- Neighbour `w` of `s` is the first step of some ray with source `s`. -/
@[expose]
def IsRayNbr (G : SimpleGraph V) [G.LocallyFinite] (s w : V) : Prop :=
  ∃ a : ℕ, IsRayNbrLen G s w a

/-- The finset of neighbours of `s` that start a ray of length `a`. -/
@[expose]
noncomputable def rayNbrsLen (G : SimpleGraph V) [G.LocallyFinite] (s : V) (a : ℕ) : Finset V := by
  classical exact (G.neighborFinset s).filter (fun w => IsRayNbrLen G s w a)

theorem rayNbrsLen_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) (a : ℕ) :
    rayNbrsLen G s a =
      @Finset.filter _ (fun w => IsRayNbrLen G s w a) (Classical.decPred _)
        (G.neighborFinset s) := rfl

/-- The finset of neighbours of `s` that start any ray. -/
@[expose]
noncomputable def rayNbrs (G : SimpleGraph V) [G.LocallyFinite] (s : V) : Finset V := by
  classical exact (G.neighborFinset s).filter (fun w => IsRayNbr G s w)

theorem rayNbrs_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    rayNbrs G s =
      @Finset.filter _ (fun w => IsRayNbr G s w) (Classical.decPred _)
        (G.neighborFinset s) := rfl

/-- **Definition `def:ray`**: `degla G s a` is the number of rays of length `a` with source `s`. -/
@[expose]
noncomputable def degla (G : SimpleGraph V) [G.LocallyFinite] (s : V) (a : ℕ) : ℕ :=
  (rayNbrsLen G s a).card

theorem degla_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) (a : ℕ) :
    degla G s a = ((rayNbrsLen G s a).card) := rfl

/-- **Definition `def:ray`**: `degl G s` is the total number of rays with source `s`. -/
@[expose]
noncomputable def degl (G : SimpleGraph V) [G.LocallyFinite] (s : V) : ℕ :=
  (rayNbrs G s).card

theorem degl_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    degl G s = ((rayNbrs G s).card) := rfl

/-- **Definition `def:ray`**: `degnl G s = deg(s) - degl(s)` is the number of non-ray neighbours
of `s`. -/
@[expose]
noncomputable def degnl (G : SimpleGraph V) [G.LocallyFinite] (s : V) : ℕ :=
  G.degree s - degl G s

theorem degnl_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    degnl G s = (G.degree s - degl G s) := rfl

/-- **Definition `def:fork`**: `s` is an `(a, b)`-fork if `a, b ≥ 1`, `s` is a source,
`degnl G s = 1`, and either `a ≠ b` with `degla s a, degla s b > 0` or `a = b` with
`degla s a > 1`. -/
@[expose]
def IsABFork (G : SimpleGraph V) [G.LocallyFinite] (a b : ℕ) (s : V) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ IsSource G s ∧ degnl G s = 1 ∧
    ((a ≠ b ∧ 0 < degla G s a ∧ 0 < degla G s b) ∨ (a = b ∧ 1 < degla G s a))

theorem IsABFork_def (G : SimpleGraph V) [G.LocallyFinite] (a b : ℕ) (s : V) :
    IsABFork G a b s = (
      1 ≤ a ∧ 1 ≤ b ∧ IsSource G s ∧ degnl G s = 1 ∧
        ((a ≠ b ∧ 0 < degla G s a ∧ 0 < degla G s b) ∨ (a = b ∧ 1 < degla G s a))) := rfl

/-- A vertex `s` is a *fork* if it is a source with `degnl G s = 1`. -/
@[expose]
def IsFork (G : SimpleGraph V) [G.LocallyFinite] (s : V) : Prop :=
  IsSource G s ∧ degnl G s = 1

theorem IsFork_def (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    IsFork G s = (IsSource G s ∧ degnl G s = 1) := rfl

/-- `fork_{a, b}(G) ≥ B`: there is an independent set of at least `B` `(a, b)`-forks. -/
@[expose]
def HasForkNumGe (G : SimpleGraph V) [G.LocallyFinite] (a b B : ℕ) : Prop :=
  ∃ S : Finset V, B ≤ S.card ∧ (∀ s ∈ S, IsABFork G a b s) ∧
    (S : Set V).Pairwise (fun u v => ¬G.Adj u v)

/-- **Definition `def:fork`**: a class of trees `𝒯` has *unbounded fork number* if for every
`B ≥ 1` there exist `a, b ≥ 1` and `T ∈ 𝒯` with `fork_{a, b}(T) ≥ B`. -/
@[expose]
def UnboundedForkNumber (𝒯 : Set Graph) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ∃ T ∈ 𝒯,
    have : T.induced.LocallyFinite := by classical infer_instance
    HasForkNumGe T.induced a b B

/-- `star_c(G) ≥ B`: `c ≥ 3` and some source `s` has at least `B` rays of length `c`. -/
@[expose]
def HasStarNumGe (G : SimpleGraph V) [G.LocallyFinite] (c B : ℕ) : Prop :=
  3 ≤ c ∧ ∃ s : V, IsSource G s ∧ B ≤ degla G s c

/-- **Definition `def:star`**: a class of trees `𝒯` has *unbounded star number* if for every
`B ≥ 1` there exist `c ≥ 3` and `T ∈ 𝒯` with `star_c(T) ≥ B`. -/
@[expose]
def UnboundedStarNumber (𝒯 : Set Graph) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ c : ℕ, 3 ≤ c ∧ ∃ T ∈ 𝒯,
    have : T.induced.LocallyFinite := by classical infer_instance
    HasStarNumGe T.induced c B

theorem UnboundedStarNumber_def (𝒯 : Set Graph) :
    UnboundedStarNumber 𝒯 = (
      ∀ B : ℕ, 1 ≤ B → ∃ c : ℕ, 3 ≤ c ∧ ∃ T ∈ 𝒯,
        have : T.induced.LocallyFinite := by classical infer_instance
        HasStarNumGe T.induced c B) := rfl

/-- **Definition `def:hal_number`**: a `hal`-gadget of order `d` and length `L` is a simple path
`x_0, ..., x_L` where every internal vertex `x_i` (`0 < i < L`) either has degree `2` or is a
source whose off-path neighbours all start rays of length `≤ d`. Allowing `d = 0` forces every
internal vertex to have degree `2`. -/
@[expose]
def IsHalGadget (G : SimpleGraph V) [G.LocallyFinite] (d L : ℕ) (x : Fin (L + 1) → V) : Prop :=
  Function.Injective x ∧
    (∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin (L + 1), (hi0 : 0 < i.1) → (hiL : i.1 < L) →
      G.degree (x i) = 2 ∨
        (IsSource G (x i) ∧
          ∀ w : V, G.Adj (x i) w →
            w ≠ x ⟨i.1 - 1, by omega⟩ → w ≠ x ⟨i.1 + 1, by omega⟩ →
            ∃ a ≤ d, IsRayNbrLen G (x i) w a)

theorem IsHalGadget_def (G : SimpleGraph V) [G.LocallyFinite] (d L : ℕ) (x : Fin (L + 1) → V) :
    IsHalGadget G d L x = (
      Function.Injective x ∧
        (∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)) ∧
        ∀ i : Fin (L + 1), (hi0 : 0 < i.1) → (hiL : i.1 < L) →
          G.degree (x i) = 2 ∨
            (IsSource G (x i) ∧
              ∀ w : V, G.Adj (x i) w →
                w ≠ x ⟨i.1 - 1, by omega⟩ → w ≠ x ⟨i.1 + 1, by omega⟩ →
                ∃ a ≤ d, IsRayNbrLen G (x i) w a)) := rfl

/-- `hal_d(G) ≥ B`: `G` contains a `hal`-gadget of order `d` and length at least `B`. -/
@[expose]
def HasHalNumGe (G : SimpleGraph V) [G.LocallyFinite] (d B : ℕ) : Prop :=
  ∃ L : ℕ, B ≤ L ∧ ∃ x : Fin (L + 1) → V, IsHalGadget G d L x

/-- **Definition `def:hal_number`**: a class of trees `𝒯` has *unbounded `hal`-number* if there
exists `d ≥ 1` such that for every `B ≥ 1` there is `T ∈ 𝒯` with `hal_d(T) ≥ B`. -/
@[expose]
def UnboundedHalNumber (𝒯 : Set Graph) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ B : ℕ, 1 ≤ B → ∃ T ∈ 𝒯,
    have : T.induced.LocallyFinite := by classical infer_instance
    HasHalNumGe T.induced d B

theorem UnboundedHalNumber_def (𝒯 : Set Graph) :
    UnboundedHalNumber 𝒯 = (
      ∃ d : ℕ, 1 ≤ d ∧ ∀ B : ℕ, 1 ≤ B → ∃ T ∈ 𝒯,
        have : T.induced.LocallyFinite := by classical infer_instance
        HasHalNumGe T.induced d B) := rfl

/-- A `hal`-gadget `x_0, ..., x_L` of order `d ≥ 1` is *strong* with `k` junctions
`x_{idx 1}, ..., x_{idx k}` if `0 = idx 0 < idx 1 < ... < idx k < idx (k+1) = L`, consecutive
indices differ by `> 2d`, and each junction has an off-path ray of length exactly `d`. -/
@[expose]
def IsStrongHalGadget (G : SimpleGraph V) [G.LocallyFinite] (d L k : ℕ)
    (x : Fin (L + 1) → V) (idx : Fin (k + 2) → ℕ) : Prop :=
  1 ≤ d ∧ IsHalGadget G d L x ∧
    idx 0 = 0 ∧ idx ⟨k + 1, by omega⟩ = L ∧
    (∀ j : Fin (k + 1), idx j.castSucc + 2 * d < idx j.succ) ∧
    ∀ j : Fin k, ∃ (hbd : idx ⟨j.1 + 1, by omega⟩ < L) (hpos : 0 < idx ⟨j.1 + 1, by omega⟩),
      ∃ w : V, G.Adj (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩) w ∧
        w ≠ x ⟨idx ⟨j.1 + 1, by omega⟩ - 1, by omega⟩ ∧
        w ≠ x ⟨idx ⟨j.1 + 1, by omega⟩ + 1, by omega⟩ ∧
        IsRayNbrLen G (x ⟨idx ⟨j.1 + 1, by omega⟩, by omega⟩) w d

/-- A strong `hal`-gadget with `k ≥ 1` junctions is *closed* if neither the first junction
`x_{idx 1}` nor the last junction `x_{idx k}` is a fork. -/
@[expose]
def IsClosedStrongHalGadget (G : SimpleGraph V) [G.LocallyFinite] (d L k : ℕ)
    (x : Fin (L + 1) → V) (idx : Fin (k + 2) → ℕ) : Prop :=
  IsStrongHalGadget G d L k x idx ∧ 1 ≤ k ∧
    ∀ (h1 : idx ⟨1, by omega⟩ ≤ L) (hk : idx ⟨k, by omega⟩ ≤ L),
      ¬IsFork G (x ⟨idx ⟨1, by omega⟩, by omega⟩) ∧
      ¬IsFork G (x ⟨idx ⟨k, by omega⟩, by omega⟩)

/-- Boundedness of `2`-path lengths on a class of graphs. -/
@[expose]
def HasBoundedTwoPaths (𝒯 : Set Graph) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ T ∈ 𝒯,
    have : T.induced.LocallyFinite := by classical infer_instance
    ∀ {u v : {w // w ∈ T.vertices}} (a : ℕ) (p : T.induced.Walk u v),
      IsTwoPath T.induced a p → a ≤ d

theorem HasBoundedTwoPaths_def (𝒯 : Set Graph) :
    HasBoundedTwoPaths 𝒯 = (
      ∃ d : ℕ, 1 ≤ d ∧ ∀ T ∈ 𝒯,
        have : T.induced.LocallyFinite := by classical infer_instance
        ∀ {u v : {w // w ∈ T.vertices}} (a : ℕ) (p : T.induced.Walk u v),
          IsTwoPath T.induced a p → a ≤ d) := rfl

end TreeDefs

/-! ### 2. Sector Characterization of Rays and Isomorphism Invariance -/

section TreeSectorAPI

variable {V : Type*}

theorem mem_rayNbrsLen_iff {G : SimpleGraph V} [G.LocallyFinite] {s w : V} {a : ℕ} :
    w ∈ rayNbrsLen G s a ↔ IsRayNbrLen G s w a := by
  classical
  simp only [rayNbrsLen, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_rayNbrs_iff {G : SimpleGraph V} [G.LocallyFinite] {s w : V} :
    w ∈ rayNbrs G s ↔ IsRayNbr G s w := by
  classical
  simp only [rayNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.1, h⟩⟩

theorem degl_le_degree (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    degl G s ≤ G.degree s := by
  classical
  rw [degl, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

theorem degnl_eq_card_filter (G : SimpleGraph V) [G.LocallyFinite] (s : V) :
    degnl G s = by
      classical exact ((G.neighborFinset s).filter (fun w => ¬IsRayNbr G s w)).card := by
  classical
  have hdisj : Disjoint ((G.neighborFinset s).filter (fun w => IsRayNbr G s w))
      ((G.neighborFinset s).filter (fun w => ¬IsRayNbr G s w)) :=
    Finset.disjoint_filter.mpr fun _ _ h hn => hn h
  have hunion : (G.neighborFinset s).filter (fun w => IsRayNbr G s w) ∪
      (G.neighborFinset s).filter (fun w => ¬IsRayNbr G s w) = G.neighborFinset s := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum : ((G.neighborFinset s).filter (fun w => IsRayNbr G s w)).card +
      ((G.neighborFinset s).filter (fun w => ¬IsRayNbr G s w)).card = G.degree s := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]
  unfold degnl degl rayNbrs
  omega

/-- Every walk along a path `x : Fin (L+1) → V` yields a `SimpleGraph.Walk`. -/
def walkOfPath {G : SimpleGraph V} :
    ∀ {L : ℕ} (x : Fin (L + 1) → V), (∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)) →
      G.Walk (x 0) (x ⟨L, Nat.lt_succ_self L⟩)
  | 0, _, _ => .nil
  | _ + 1, x, hadj =>
    .cons (hadj 0) (walkOfPath (fun i => x i.succ) (fun i => hadj i.succ))

theorem walkOfPath_length {G : SimpleGraph V} :
    ∀ {L : ℕ} (x : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)),
      (walkOfPath x hadj).length = L := by
  intro L
  induction L with
  | zero => intro _ _; rfl
  | succ L ih =>
    intro x hadj
    change (walkOfPath (fun i => x i.succ) (fun i => hadj i.succ)).length + 1 = L + 1
    rw [ih]

theorem walkOfPath_getVert {G : SimpleGraph V} :
    ∀ {L : ℕ} (x : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ))
      (i : ℕ) (hi : i ≤ L),
      (walkOfPath x hadj).getVert i = x ⟨i, Nat.lt_succ_of_le hi⟩ := by
  intro L
  induction L with
  | zero =>
    intro x _ i hi
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ L ih =>
    intro x hadj i hi
    cases i with
    | zero => rfl
    | succ i =>
      change (walkOfPath (fun j => x j.succ) (fun j => hadj j.succ)).getVert i = _
      rw [ih (fun j => x j.succ) (fun j => hadj j.succ) i (by omega)]
      rfl

theorem walkOfPath_support {G : SimpleGraph V} :
    ∀ {L : ℕ} (x : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)),
      (walkOfPath x hadj).support = (List.finRange (L + 1)).map x := by
  intro L
  induction L with
  | zero => intro x _; simp [walkOfPath, List.finRange_succ]
  | succ L ih =>
    intro x hadj
    change x 0 :: (walkOfPath (fun j => x j.succ) (fun j => hadj j.succ)).support = _
    rw [ih]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    rfl

theorem walkOfPath_isPath {G : SimpleGraph V} {L : ℕ} (x : Fin (L + 1) → V)
    (hinj : Function.Injective x) (hadj : ∀ i : Fin L, G.Adj (x i.castSucc) (x i.succ)) :
    (walkOfPath x hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkOfPath_support]
  exact (List.nodup_finRange (L + 1)).map hinj

/-- On a simple path `p`, taking until `p.getVert i` (`i ≤ p.length`) has length `i` and agrees
with `p.getVert j` for all `j ≤ i`. -/
private theorem isPath_takeUntil_getVert {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    ∀ {i : ℕ}, i ≤ p.length →
      (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).length = i ∧
        ∀ j ≤ i, (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).getVert j = p.getVert j := by
  induction p with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine ⟨rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | @cons a b c hab q ih =>
    intro i hi
    have hq : q.IsPath := hp.of_cons
    cases i with
    | zero =>
      refine ⟨?_, fun j hj => ?_⟩
      · simp [SimpleGraph.Walk.takeUntil]; rfl
      · have hj0 : j = 0 := by omega
        subst hj0
        simp [SimpleGraph.Walk.takeUntil]; rfl
    | succ i =>
      have hi' : i ≤ q.length := by simpa using hi
      have hne : a ≠ q.getVert i := by
        intro heq
        have hmem : a ∈ q.support := heq ▸ q.getVert_mem_support i
        exact (List.nodup_cons.mp hp.support_nodup).1 hmem
      obtain ⟨hlen, hgv⟩ := ih hq hi'
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      have htake : (SimpleGraph.Walk.cons hab q).takeUntil (q.getVert i)
          ((SimpleGraph.Walk.cons hab q).getVert_mem_support (i + 1)) =
          SimpleGraph.Walk.cons hab (q.takeUntil (q.getVert i) (q.getVert_mem_support i)) := by
        simp [SimpleGraph.Walk.takeUntil, hne]
      refine ⟨?_, ?_⟩
      · rw [htake, SimpleGraph.Walk.length_cons, hlen]
      · intro j hj
        rw [htake]
        cases j with
        | zero => rfl
        | succ j =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          exact hgv j (by omega)

/-- In a rooted tree `(T, o)`, for any `v ≠ o`, `degree v = (childrenFinset o v).card + 1`. -/
theorem degree_eq_card_children_add_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    T.degree v = (hT.childrenFinset o v).card + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : T.neighborFinset v = insert (hT.treeParent o v) (hT.childrenFinset o v) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      SimpleGraph.IsTree.mem_childrenFinset_iff]
    rw [hT.adj_iff_isChild_or_isChild (o := o)]
    constructor
    · rintro (hc | hp)
      · exact Or.inr hc
      · exact Or.inl ((hT.treeParent_eq_iff hv).mpr hp).symm
    · rintro (rfl | hc)
      · exact Or.inr (hT.isChild_treeParent hv)
      · exact Or.inl hc
  have hnotmem : hT.treeParent o v ∉ hT.childrenFinset o v := by
    rw [SimpleGraph.IsTree.mem_childrenFinset_iff]
    intro hc
    exact hT.notMem_sector_of_isChild (hT.isChild_treeParent hv) hc.isAncestor
  rw [hpart, Finset.card_insert_of_notMem hnotmem, add_comm]

/-- If `v` is an ancestor of `w` in `(T, o)` with `v ≠ o`, and `c` is a child of `v` in `(T, o)`,
then the sector of `c` rooted at `v` equals the sector of `c` rooted at `o`. -/
theorem sector_eq_sector_of_isChild {T : SimpleGraph V} (hT : T.IsTree) {o v c : V}
    (hvc : hT.IsChild o v c) :
    hT.sector v c = hT.sector o c := by
  ext x
  simp only [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
  have hvc_dist : T.dist o c = T.dist o v + 1 := hvc.vertexLength_eq
  have hvc1 : T.dist v c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvc.adj
  constructor
  · intro h
    have hnot : v ∉ (hT.uniquePath c x).support := by
      intro hvx
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hvx
      rw [SimpleGraph.dist_comm (u := c) (v := v), hvc1] at h1
      omega
    have hpath : ((hT.uniquePath o c).append (hT.uniquePath c x)).IsPath := by
      have hp1 := hT.uniquePath_isPath o c
      have hp2 := hT.uniquePath_isPath c x
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.Nodup.append hp1.support_nodup (hp2.support_nodup.tail) ?_
      intro u hu1 hu2
      have hu2' : u ∈ (hT.uniquePath c x).support := List.mem_of_mem_tail hu2
      have huc : u ≠ c := by
        intro huc
        have hnd := hp2.support_nodup
        have hcons : (hT.uniquePath c x).support = c :: (hT.uniquePath c x).support.tail := by
          cases hT.uniquePath c x <;> rfl
        rw [hcons] at hnd
        rw [huc] at hu2
        exact (List.nodup_cons.mp hnd).1 hu2
      have h1 : hT.IsAncestor o u c := hu1
      have h1' : hT.IsAncestor o u v := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvc.ne_root).mp h1 with rfl | ha
        · exact absurd rfl huc
        · rwa [hT.isAncestor_treeParent_of_isChild hvc] at ha
      have hvu : v ∈ (hT.uniquePath u c).support := by
        have hadd1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1'
        have hadd2 := hT.isAncestor_iff_dist_add_dist_eq.mp h1
        have hadd3 : T.dist u v + T.dist v c = T.dist u c := by rw [hvc1]; omega
        exact hT.isAncestor_iff_dist_add_dist_eq.mpr hadd3
      have hvx : v ∈ (hT.uniquePath c x).support := by
        have hcu : (hT.uniquePath c u).append (hT.uniquePath u x) = hT.uniquePath c x :=
          hT.uniquePath_append_of_mem_support hu2'
        rw [← hcu, SimpleGraph.Walk.mem_support_append_iff]
        left
        rw [← hT.uniquePath_reverse u c, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hvu
      exact hnot hvx
    have heq := hT.uniquePath_eq_of_isPath hpath
    have hlen := congrArg SimpleGraph.Walk.length heq
    rw [SimpleGraph.Walk.length_append, hT.uniquePath_length_eq_dist,
      hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist] at hlen
    exact hlen
  · intro h
    have hvx : hT.IsAncestor o v x :=
      hT.isAncestor_trans hvc.isAncestor (hT.isAncestor_iff_dist_add_dist_eq.mpr h)
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hvx
    omega

/-- Key structural characterization of ray neighbours in a finite tree:
for a source `s` and neighbour `w` of `s`, `w` starts a ray of length `a` iff every vertex in
`hT.sector s w` has degree `≤ 2` and `(Finset.univ.filter (· ∈ hT.sector s w)).card = a`. -/
theorem isRayNbrLen_iff_sector [Fintype V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {s w : V} (hs : IsSource T s) (hsw : T.Adj s w) (a : ℕ) :
    IsRayNbrLen T s w a ↔
      (∀ x ∈ hT.sector s w, T.degree x ≤ 2) ∧
        (by classical exact (Finset.univ.filter (· ∈ hT.sector s w)).card) = a := by
  classical
  have hchild_sw : hT.IsChild s s w := ⟨hsw, hT.isAncestor_root s w⟩
  constructor
  · rintro ⟨_, ℓ, p, ⟨⟨hp, hlen, ha, _, _, hinner⟩, _, hdegℓ⟩, hget1⟩
    have hdist_p : ∀ j ≤ p.length, T.dist s (p.getVert j) = j := fun j hj => by
      have ht := hT.uniquePath_eq_of_isPath (hp.takeUntil (p.getVert_mem_support j))
      rw [← hT.uniquePath_length_eq_dist, ← ht, (isPath_takeUntil_getVert hp hj).1]
    have hsec_eq : ∀ x : V, x ∈ hT.sector s w ↔
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ a ∧ x = p.getVert i := by
      intro x
      constructor
      · intro hx
        have hstep : ∀ k : ℕ, ∀ y : V, y ∈ hT.sector s w → T.dist s y = k →
            k ≤ a ∧ y = p.getVert k := by
          intro k
          induction k with
          | zero =>
            intro y hy hd
            have hys : y = s := (hT.connected.dist_eq_zero_iff.mp hd).symm
            subst hys
            exact absurd hy (hT.notMem_sector_of_isChild hchild_sw)
          | succ k ih =>
            intro y hy hd
            by_cases hk0 : k = 0
            · subst hk0
              have hyw : y = w := by
                have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hy
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hsw] at hadd
                have hwy0 : T.dist w y = 0 := by omega
                exact (hT.connected.dist_eq_zero_iff.mp hwy0).symm
              exact ⟨ha, hyw.trans hget1.symm⟩
            · have hy_ne : y ≠ s := fun h => by rw [h, SimpleGraph.dist_self] at hd; omega
              set u := hT.treeParent s y
              have hu_dist : T.dist s u = k := by
                have hcd : T.dist s y = T.dist s u + 1 :=
                  (hT.isChild_treeParent hy_ne).vertexLength_eq
                omega
              have hu_sec : u ∈ hT.sector s w := by
                rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy_ne).mp hy with rfl | ha'
                · have hdw : T.dist s w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hsw
                  omega
                · exact ha'
              obtain ⟨hk_le, hu_eq⟩ := ih u hu_sec hu_dist
              have hu_ne : u ≠ s := fun h => by rw [h, SimpleGraph.dist_self] at hu_dist; omega
              have hk_lt : k < a := by
                by_contra hge
                have hka : k = a := by omega
                subst hka
                have huℓ : u = ℓ := by rw [hu_eq, ← hlen, SimpleGraph.Walk.getVert_length]
                have hdeg1 : T.degree u = 1 := huℓ ▸ hdegℓ
                have hdeg_c := degree_eq_card_children_add_one hT s hu_ne
                have hpos : 0 < (hT.childrenFinset s u).card :=
                  Finset.card_pos.mpr ⟨y, (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr
                    (hT.isChild_treeParent hy_ne)⟩
                omega
              have hdeg2 : T.degree u = 2 := by rw [hu_eq]; exact hinner k (by omega) hk_lt
              have hdeg_c := degree_eq_card_children_add_one hT s hu_ne
              have hcard1 : (hT.childrenFinset s u).card = 1 := by omega
              have hp_next_child : hT.IsChild s u (p.getVert (k + 1)) := by
                rw [hT.isChild_iff_adj_and_dist_eq]
                refine ⟨hu_eq ▸ p.adj_getVert_succ (by omega), ?_⟩
                rw [hu_dist, hdist_p (k + 1) (by omega)]
              have hy_mem : y ∈ hT.childrenFinset s u :=
                (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr (hT.isChild_treeParent hy_ne)
              have hnext_mem : p.getVert (k + 1) ∈ hT.childrenFinset s u :=
                (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hp_next_child
              obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
              rw [hc, Finset.mem_singleton] at hy_mem hnext_mem
              exact ⟨by omega, hy_mem.trans hnext_mem.symm⟩
        obtain ⟨hle, heq⟩ := hstep (T.dist s x) x hx rfl
        have hpos : 1 ≤ T.dist s x :=
          hT.connected.pos_dist_of_ne (fun h => hT.notMem_sector_of_isChild hchild_sw (h ▸ hx))
        exact ⟨T.dist s x, hpos, hle, heq⟩
      · rintro ⟨i, hi1, hia, rfl⟩
        rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
        have hmem_p : p.getVert i ∈ p.support := p.getVert_mem_support i
        have htake_eq : p.takeUntil (p.getVert i) hmem_p = hT.uniquePath s (p.getVert i) :=
          hT.uniquePath_eq_of_isPath (hp.takeUntil hmem_p)
        rw [← htake_eq]
        have h1 : (p.takeUntil (p.getVert i) hmem_p).getVert 1 = w := by
          rw [(isPath_takeUntil_getVert hp (by omega)).2 1 hi1, hget1]
        rw [← h1]
        exact SimpleGraph.Walk.getVert_mem_support _ 1
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (hsec_eq x).mp hx with ⟨i, hi1, hia, rfl⟩
      by_cases hlt : i < a
      · rw [hinner i hi1 hlt]
      · have heq : i = a := by omega
        subst heq
        rw [← hlen, SimpleGraph.Walk.getVert_length, hdegℓ]; omega
    · have hbi : (Finset.univ.filter (· ∈ hT.sector s w)) =
          (Finset.univ : Finset (Fin a)).map
            ⟨fun i : Fin a => p.getVert (i.1 + 1), fun i j hij => Fin.ext (by
              dsimp only at hij
              have hnd := hp.support_nodup
              have hi' : i.1 + 1 < p.support.length := by
                rw [SimpleGraph.Walk.length_support]; omega
              have hj' : j.1 + 1 < p.support.length := by
                rw [SimpleGraph.Walk.length_support]; omega
              have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p
                (by omega : i.1 + 1 ≤ p.length)
              have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p
                (by omega : j.1 + 1 ≤ p.length)
              have helem : p.support[i.1 + 1]'hi' = p.support[j.1 + 1]'hj' := by
                rw [← h1, ← h2, hij]
              have := hnd.getElem_inj_iff.mp helem
              omega)⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hsec_eq]
        constructor
        · rintro ⟨i, hi1, hia, rfl⟩
          refine ⟨⟨i - 1, by omega⟩, ?_⟩
          change p.getVert (i - 1 + 1) = p.getVert i
          congr 1; omega
        · rintro ⟨i, rfl⟩
          exact ⟨i.1 + 1, by omega, by omega, rfl⟩
      rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨hdeg, hcard⟩
    have hne : (Finset.univ.filter (· ∈ hT.sector s w)).Nonempty :=
      ⟨w, by simp⟩
    obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := Finset.exists_max_image _ (fun x => T.dist s x) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ_mem
    have hℓ_ne : ℓ ≠ s := fun h => hT.notMem_sector_of_isChild hchild_sw (h ▸ hℓ_mem)
    have hℓ_deg1 : T.degree ℓ = 1 := by
      have hdc := degree_eq_card_children_add_one hT s hℓ_ne
      have h0 : (hT.childrenFinset s ℓ).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rw [SimpleGraph.IsTree.mem_childrenFinset_iff] at hc
        have hc_sec : c ∈ hT.sector s w := hT.isAncestor_trans hℓ_mem hc.isAncestor
        have hle := hℓ_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_sec⟩)
        have hcd : T.dist s c = T.dist s ℓ + 1 := hc.vertexLength_eq
        omega
      omega
    let p := hT.uniquePath s ℓ
    have hp := hT.uniquePath_isPath s ℓ
    have hplen : p.length = T.dist s ℓ := hT.uniquePath_length_eq_dist s ℓ
    have hp_pos : 1 ≤ p.length := by rw [hplen]; exact hT.connected.pos_dist_of_ne hℓ_ne.symm
    have hdist_p : ∀ j ≤ p.length, T.dist s (p.getVert j) = j := fun j hj => by
      have ht := hT.uniquePath_eq_of_isPath (hp.takeUntil (p.getVert_mem_support j))
      rw [← hT.uniquePath_length_eq_dist, ← ht, (isPath_takeUntil_getVert hp hj).1]
    have hp_get1 : p.getVert 1 = w := by
      have h1 := hT.uniquePath_append_of_mem_support hℓ_mem
      have hlen1 : (hT.uniquePath s w).length = 1 := by
        rw [hT.uniquePath_length_eq_dist, SimpleGraph.dist_eq_one_iff_adj.mpr hsw]
      dsimp only [p]
      rw [← h1, SimpleGraph.Walk.getVert_append, hlen1]
      simp
    have hp_inner : ∀ i : ℕ, 0 < i → i < p.length → T.degree (p.getVert i) = 2 := by
      intro i hi0 hia
      have hv_sec : p.getVert i ∈ hT.sector s w := by
        have htake : p.takeUntil (p.getVert i) (p.getVert_mem_support i) =
            hT.uniquePath s (p.getVert i) :=
          hT.uniquePath_eq_of_isPath (hp.takeUntil (p.getVert_mem_support i))
        rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← htake]
        have h1 : (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).getVert 1 = w := by
          rw [(isPath_takeUntil_getVert hp (le_of_lt hia)).2 1 hi0, hp_get1]
        rw [← h1]
        exact SimpleGraph.Walk.getVert_mem_support _ 1
      have hle2 := hdeg _ hv_sec
      have hne_s : p.getVert i ≠ s := fun h =>
        hT.notMem_sector_of_isChild hchild_sw (Eq.mp (congrArg (· ∈ hT.sector s w) h) hv_sec)
      have hdc := degree_eq_card_children_add_one hT s hne_s
      have hchild_next : hT.IsChild s (p.getVert i) (p.getVert (i + 1)) := by
        rw [hT.isChild_iff_adj_and_dist_eq]
        exact ⟨p.adj_getVert_succ hia,
          by rw [hdist_p i (le_of_lt hia), hdist_p (i + 1) hia]⟩
      have hpos : 1 ≤ (hT.childrenFinset s (p.getVert i)).card :=
        Finset.card_pos.mpr ⟨p.getVert (i + 1),
          (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hchild_next⟩
      omega
    have hray : IsRayNbrLen T s w p.length :=
      ⟨hsw, ℓ, p, ⟨⟨hp, rfl, hp_pos, by unfold IsSource at hs; omega, by omega, hp_inner⟩,
        hs, hℓ_deg1⟩, hp_get1⟩
    have hcard_p : (Finset.univ.filter (· ∈ hT.sector s w)).card = p.length := by
      have hsec_eq : ∀ x : V, x ∈ hT.sector s w ↔
          ∃ i : ℕ, 1 ≤ i ∧ i ≤ p.length ∧ x = p.getVert i := by
        intro x
        constructor
        · intro hx
          have hstep : ∀ k : ℕ, ∀ y : V, y ∈ hT.sector s w → T.dist s y = k →
              k ≤ p.length ∧ y = p.getVert k := by
            intro k
            induction k with
            | zero =>
              intro y hy hd
              have hys : y = s := (hT.connected.dist_eq_zero_iff.mp hd).symm
              subst hys; exact absurd hy (hT.notMem_sector_of_isChild hchild_sw)
            | succ k ih =>
              intro y hy hd
              by_cases hk0 : k = 0
              · subst hk0
                have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hy
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hsw] at hadd
                have hyw : y = w := (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
                exact ⟨hp_pos, hyw.trans hp_get1.symm⟩
              · have hy_ne : y ≠ s := fun h => by rw [h, SimpleGraph.dist_self] at hd; omega
                set u := hT.treeParent s y
                have hu_dist : T.dist s u = k := by
                  have hcd : T.dist s y = T.dist s u + 1 :=
                    (hT.isChild_treeParent hy_ne).vertexLength_eq
                  omega
                have hu_sec : u ∈ hT.sector s w := by
                  rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy_ne).mp hy with rfl | ha'
                  · have hdw : T.dist s w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hsw; omega
                  · exact ha'
                obtain ⟨hk_le, hu_eq⟩ := ih u hu_sec hu_dist
                have hk_lt : k < p.length := by
                  have hle_max := hℓ_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
                  omega
                have hdeg2 : T.degree u = 2 := by rw [hu_eq]; exact hp_inner k (by omega) hk_lt
                have hu_ne : u ≠ s := fun h => by rw [h, SimpleGraph.dist_self] at hu_dist; omega
                have hdc := degree_eq_card_children_add_one hT s hu_ne
                have hcard1 : (hT.childrenFinset s u).card = 1 := by omega
                have hp_next_child : hT.IsChild s u (p.getVert (k + 1)) := by
                  rw [hT.isChild_iff_adj_and_dist_eq]
                  exact ⟨hu_eq ▸ p.adj_getVert_succ hk_lt,
                    by rw [hu_dist, hdist_p (k + 1) (by omega)]⟩
                have hy_mem : y ∈ hT.childrenFinset s u :=
                  (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr (hT.isChild_treeParent hy_ne)
                have hnext_mem : p.getVert (k + 1) ∈ hT.childrenFinset s u :=
                  (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hp_next_child
                obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
                rw [hc, Finset.mem_singleton] at hy_mem hnext_mem
                exact ⟨by omega, hy_mem.trans hnext_mem.symm⟩
          obtain ⟨hle, heq⟩ := hstep (T.dist s x) x hx rfl
          have hpos : 1 ≤ T.dist s x :=
            hT.connected.pos_dist_of_ne (fun h => hT.notMem_sector_of_isChild hchild_sw (h ▸ hx))
          exact ⟨T.dist s x, hpos, hle, heq⟩
        · rintro ⟨i, hi1, hia, rfl⟩
          have ht := hT.uniquePath_eq_of_isPath (hp.takeUntil (p.getVert_mem_support i))
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← ht]
          have h1 : (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).getVert 1 = w := by
            rw [(isPath_takeUntil_getVert hp hia).2 1 hi1, hp_get1]
          rw [← h1]; exact SimpleGraph.Walk.getVert_mem_support _ 1
      have hbi : (Finset.univ.filter (· ∈ hT.sector s w)) =
          (Finset.univ : Finset (Fin p.length)).map
            ⟨fun i : Fin p.length => p.getVert (i.1 + 1), fun i j hij => Fin.ext (by
              dsimp only at hij
              have hnd := hp.support_nodup
              have hi' : i.1 + 1 < p.support.length := by
                rw [SimpleGraph.Walk.length_support]; omega
              have hj' : j.1 + 1 < p.support.length := by
                rw [SimpleGraph.Walk.length_support]; omega
              have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p
                (by omega : i.1 + 1 ≤ p.length)
              have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p
                (by omega : j.1 + 1 ≤ p.length)
              have helem : p.support[i.1 + 1]'hi' = p.support[j.1 + 1]'hj' := by
                rw [← h1, ← h2, hij]
              have := hnd.getElem_inj_iff.mp helem
              omega)⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hsec_eq]
        constructor
        · rintro ⟨i, hi1, hia, rfl⟩
          refine ⟨⟨i - 1, by omega⟩, ?_⟩
          change p.getVert (i - 1 + 1) = p.getVert i
          congr 1; omega
        · rintro ⟨i, rfl⟩
          exact ⟨i.1 + 1, by omega, by omega, rfl⟩
      rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hpa : p.length = a := hcard_p.symm.trans hcard
    rwa [hpa] at hray

theorem isRayNbr_iff_sector [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {s w : V} (hs : IsSource T s) (hsw : T.Adj s w) :
    IsRayNbr T s w ↔ ∀ x ∈ hT.sector s w, T.degree x ≤ 2 := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨a, ha⟩
    exact ((isRayNbrLen_iff_sector hT hs hsw a).mp ha).1
  · intro hdeg
    exact ⟨(Finset.univ.filter (· ∈ hT.sector s w)).card,
      (isRayNbrLen_iff_sector hT hs hsw _).mpr ⟨hdeg, rfl⟩⟩

theorem not_isRayNbr_iff_exists_source [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {s w : V} (hs : IsSource T s) (hsw : T.Adj s w) :
    ¬IsRayNbr T s w ↔ ∃ x ∈ hT.sector s w, IsSource T x := by
  rw [isRayNbr_iff_sector hT hs hsw]
  push Not
  exact ⟨fun ⟨x, hx, hd⟩ => ⟨x, hx, by unfold IsSource; omega⟩,
    fun ⟨x, hx, hd⟩ => ⟨x, hx, by unfold IsSource at hd; omega⟩⟩

theorem isRayNbrLen_unique [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {s w : V} {a b : ℕ} (ha : IsRayNbrLen T s w a) (hb : IsRayNbrLen T s w b) :
    a = b := by
  let _ := Fintype.ofFinite V
  have hs : IsSource T s := ha.2.choose_spec.choose_spec.1.2.1
  have h1 := ((isRayNbrLen_iff_sector hT hs ha.1 a).mp ha).2
  have h2 := ((isRayNbrLen_iff_sector hT hs hb.1 b).mp hb).2
  exact h1.symm.trans h2

theorem isRayNbrLen_pos {T : SimpleGraph V} [T.LocallyFinite] {s w : V} {a : ℕ}
    (ha : IsRayNbrLen T s w a) : 1 ≤ a :=
  ha.2.choose_spec.choose_spec.1.1.2.2.1

theorem isFork_iff_exists_isABFork {T : SimpleGraph V} [T.LocallyFinite]
    {s : V} : IsFork T s ↔ ∃ a b : ℕ, IsABFork T a b s := by
  classical
  constructor
  · rintro ⟨hs, hnl⟩
    have hdegl : 2 ≤ degl T s := by
      have hle := degl_le_degree T s
      unfold IsSource at hs; unfold degnl at hnl; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
      Finset.one_lt_card.mp (show 1 < (rayNbrs T s).card by unfold degl at hdegl; omega)
    rw [mem_rayNbrs_iff] at hw₁ hw₂
    rcases hw₁ with ⟨a, ha⟩
    rcases hw₂ with ⟨b, hb⟩
    refine ⟨a, b, isRayNbrLen_pos ha, isRayNbrLen_pos hb, hs, hnl, ?_⟩
    by_cases hab : a = b
    · right
      subst hab
      refine ⟨rfl, Finset.one_lt_card.mpr ⟨w₁, mem_rayNbrsLen_iff.mpr ha,
        w₂, mem_rayNbrsLen_iff.mpr hb, hne⟩⟩
    · left
      exact ⟨hab, Finset.card_pos.mpr ⟨w₁, mem_rayNbrsLen_iff.mpr ha⟩,
        Finset.card_pos.mpr ⟨w₂, mem_rayNbrsLen_iff.mpr hb⟩⟩
  · rintro ⟨_, _, _, _, hs, hnl, _⟩; exact ⟨hs, hnl⟩

/-- In a tree with all `2`-paths of length `≤ d`, every ray has length `≤ d`, so every fork is
an `(a, b)`-fork for some `1 ≤ a, b ≤ d`. -/
theorem exists_isABFork_le_of_isFork {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d)
    {s : V} (hf : IsFork T s) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ d ∧ 1 ≤ b ∧ b ≤ d ∧ IsABFork T a b s := by
  classical
  have hdegl : 2 ≤ degl T s := by
    have hle := degl_le_degree T s
    have hs := hf.1; have hnl := hf.2; unfold IsSource at hs; unfold degnl at hnl; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
    Finset.one_lt_card.mp (show 1 < (rayNbrs T s).card by unfold degl at hdegl; omega)
  rw [mem_rayNbrs_iff] at hw₁ hw₂
  rcases hw₁ with ⟨a, ha⟩
  rcases hw₂ with ⟨b, hb⟩
  have had : a ≤ d := by
    rcases ha.2 with ⟨ℓ, p, hr, _⟩; exact h2p a p hr.1
  have hbd : b ≤ d := by
    rcases hb.2 with ⟨ℓ, p, hr, _⟩; exact h2p b p hr.1
  refine ⟨a, b, isRayNbrLen_pos ha, had, isRayNbrLen_pos hb, hbd,
    isRayNbrLen_pos ha, isRayNbrLen_pos hb, hf.1, hf.2, ?_⟩
  by_cases hab : a = b
  · right; subst hab
    exact ⟨rfl, Finset.one_lt_card.mpr ⟨w₁, mem_rayNbrsLen_iff.mpr ha,
      w₂, mem_rayNbrsLen_iff.mpr hb, hne⟩⟩
  · left
    exact ⟨hab, Finset.card_pos.mpr ⟨w₁, mem_rayNbrsLen_iff.mpr ha⟩,
      Finset.card_pos.mpr ⟨w₂, mem_rayNbrsLen_iff.mpr hb⟩⟩

/-- Isomorphism invariance of `IsTwoPath`, `IsSource`, `IsRayNbrLen`, `degla`, `degl`, `degnl`,
and `IsFork`. -/
theorem iso_isTwoPath {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) {u v : V} {a : ℕ} {p : G.Walk u v} :
    IsTwoPath H a (p.map e.toHom) ↔ IsTwoPath G a p := by
  have hpath : (p.map e.toHom).IsPath ↔ p.IsPath := by
    simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact List.nodup_map_iff e.injective
  have hdeg : ∀ x : V, H.degree (e.toHom x) = G.degree x := fun x => e.degree_eq x
  have hgv : ∀ i : ℕ, (p.map e.toHom).getVert i = e.toHom (p.getVert i) := fun i =>
    SimpleGraph.Walk.getVert_map e.toHom p i
  unfold IsTwoPath
  refine and_congr hpath (and_congr (by rw [SimpleGraph.Walk.length_map])
    (and_congr Iff.rfl (and_congr (by rw [hdeg]) (and_congr (by rw [hdeg])
      (forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => by
        rw [hgv, hdeg])))))

theorem iso_isSource {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (v : V) :
    IsSource H (e v) ↔ IsSource G v := by
  simp only [IsSource, e.degree_eq]

private theorem iso_isRayNbrLen_fwd {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) {s w : V} {a : ℕ}
    (h : IsRayNbrLen G s w a) : IsRayNbrLen H (e s) (e w) a := by
  rcases h with ⟨hadj, ℓ, p, ⟨h2p, hs, hdeg⟩, hget1⟩
  refine ⟨e.map_rel_iff.mpr hadj, e ℓ, p.map e.toHom,
    ⟨(iso_isTwoPath e).mpr h2p, (iso_isSource e s).mpr hs, by rwa [e.degree_eq]⟩, ?_⟩
  rw [SimpleGraph.Walk.getVert_map, hget1]
  rfl

theorem iso_isRayNbrLen {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (s w : V) (a : ℕ) :
    IsRayNbrLen H (e s) (e w) a ↔ IsRayNbrLen G s w a := by
  refine ⟨fun h => ?_, fun h => iso_isRayNbrLen_fwd e h⟩
  have h' := iso_isRayNbrLen_fwd e.symm h
  rwa [e.symm_apply_apply, e.symm_apply_apply] at h'

theorem iso_degla {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (s : V) (a : ℕ) :
    degla H (e s) a = degla G s a := by
  classical
  unfold degla
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [mem_rayNbrsLen_iff] at hw ⊢
    rw [← iso_isRayNbrLen e, e.apply_symm_apply]; exact hw
  · intro _ _ _ _ h; exact e.symm.injective h
  · intro w hw
    rw [mem_rayNbrsLen_iff] at hw
    exact ⟨e w, mem_rayNbrsLen_iff.mpr ((iso_isRayNbrLen e s w a).mpr hw), e.symm_apply_apply w⟩

theorem iso_degl {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (s : V) :
    degl H (e s) = degl G s := by
  classical
  unfold degl
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [mem_rayNbrs_iff] at hw ⊢
    rcases hw with ⟨a, ha⟩
    exact ⟨a, by rw [← iso_isRayNbrLen e, e.apply_symm_apply]; exact ha⟩
  · intro _ _ _ _ h; exact e.symm.injective h
  · intro w hw
    rw [mem_rayNbrs_iff] at hw
    rcases hw with ⟨a, ha⟩
    exact ⟨e w, mem_rayNbrs_iff.mpr ⟨a, (iso_isRayNbrLen e s w a).mpr ha⟩, e.symm_apply_apply w⟩

theorem iso_degnl {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (s : V) :
    degnl H (e s) = degnl G s := by
  simp only [degnl, e.degree_eq, iso_degl]

theorem iso_isFork {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (s : V) :
    IsFork H (e s) ↔ IsFork G s := by
  simp only [IsFork, iso_isSource, iso_degnl]

end TreeSectorAPI

end Papers.arxiv_2301_01696
